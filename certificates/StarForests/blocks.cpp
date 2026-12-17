// Independent checker for diagonal star-forest certificates.
// c++ -std=c++17 -O3 blocks.cpp -o blocks && ./blocks < schedule.txt
// Input for each case: p, depth of remembered prefix, then hexadecimal masks.
// Packed capacities are integers. No tolerance or random choices are used.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Amount = int64_t;
using Cell = vector<int>;
using Partition = vector<Cell>;
void require(bool ok, const char *message) {
    if (!ok) throw runtime_error(message);
}

// A finite network. Each adjacent pair of arcs forms one residual pair.
struct Network {
    struct Arc { int to; Amount free; };
    vector<Arc> arcs;
    vector<vector<int>> edges;
    vector<int> level, next, pending;
    Network(int n) : edges(n), level(n), next(n), pending(n) {}
    void start() {
        for (auto &e : edges) e.clear();
        arcs.clear();
    }
    void add(int x, int y, Amount c) {
        require(c>=0, "negative capacity");
        edges[x].push_back(int(arcs.size()));
        arcs.push_back({y,c});
        edges[y].push_back(int(arcs.size()));
        arcs.push_back({x,0});
    }
    bool label() {
        fill(level.begin(),level.end(),-1);
        level[0]=0;
        pending[0]=0;
        int top=1;
        for (int k=0; k<top; ++k) {
            int x=pending[k];
            for (int id : edges[x]) {
                auto e=arcs[id];
                if (e.free && level[e.to]<0) {
                    level[e.to]=level[x]+1;
                    pending[top++]=e.to;
                }
            }
        }
        return level[1]>=0;
    }
    Amount route(int x, Amount budget) {
        if (x==1) return budget;
        Amount used=0;
        for (int &i=next[x]; i<int(edges[x].size()); ++i) {
            int id=edges[x][i];
            auto &e=arcs[id];
            if (e.free && level[e.to]==level[x]+1) {
                Amount got=route(e.to,min(budget-used,e.free));
                used+=got;
                e.free-=got;
                arcs[id^1].free+=got;
                if (used==budget) break;
            }
        }
        return used;
    }
    bool fill_all(Amount target) {
        while (target>0) {
            if (!label()) return false;
            fill(next.begin(),next.end(),0);
            Amount sent=route(0,target);
            require(sent>0, "no progress");
            target-=sent;
        }
        return target==0;
    }
};

struct Instance {
    int p, depth, n, end_paths=0, cells=0;
    Amount choose[25][25]={};
    // A mask is shared only for prefixes with the same key.
    map<pair<string,int>,string> masks;
    map<pair<int,Cell>,Amount> layers;
    vector<vector<Amount>> filled;
    Instance(int p0,int d0) : p(p0), depth(d0), n(2<<p0),
                              filled(2*p0+1,vector<Amount>(n,0)) {
        for (int r=0; r<=2*p; ++r) {
            choose[r][0]=1;
            for (int l=1; l<=r; ++l)
                choose[r][l]=choose[r-1][l-1]+choose[r-1][l];
        }
    }
    void visit(const string &prefix, int d, const Partition &parts) {
        int r=2*p-int(prefix.size());
        require(int(parts.size())==(1<<d), "cell count");
        for (auto &I:parts) require(int(I.size())==(n>>d), "cell size");
        if (r<=5 || (d>0 && r>=2*(p-d))) {
            ++end_paths;
            cells+=int(parts.size());
            for (int l=0; l<=r; ++l) {
                int h=1<<(d+l), t=1<<l;
                for (auto &I:parts) {
                    int count=0;
                    for (int i:I) if (i<h) {
                        filled[d+l][i]+=choose[r][l];
                        ++count;
                    }
                    require(count==min(int(I.size()),t), "unbalanced dyadic prefix");
                    if (1<h && h<n) layers[{h,I}]+=choose[r][l];
                }
            }
            return;
        }
        auto key=make_pair(prefix.substr(0,depth),d);
        string &m=masks[key];
        if (m.empty()) {
            require(bool(cin>>m) && int(m.size())==n/4, "missing or wrong-sized mask");
            reverse(m.begin(),m.end());
            for (char &c:m) {
                size_t v=string("0123456789abcdef").find(c);
                require(v<16, "bad hexadecimal digit");
                c=char(v);
            }
        }
        Partition pure;
        for (auto &I:parts) {
            Cell split[2];
            for (int i:I) split[(m[i/4]>>(i%4))&1].push_back(i);
            pure.push_back(std::move(split[0]));
            pure.push_back(std::move(split[1]));
        }
        visit(prefix+"P",d+1,pure);
        visit(prefix+"M",d,parts);
    }
    void check() {
        Cell labels(n);
        iota(labels.begin(),labels.end(),0);
        visit("",0,{labels});
        for (int j=0; j<=2*p; ++j)
            for (int i=0; i<n; ++i)
                require(filled[j][i]==(i<(1<<j)?choose[2*p][j]:0), "wrong step vector");
        Network net(n+int(layers.size())+2);
        int blocks=0;
        for (int a=0; a<n; ++a) for (int b=a+2; b<=n; ++b) {
            Amount each=0;
            for (int j=1;j<=p;++j) {
                int h=1<<j;
                if (a<h && h<b) each+=choose[2*p][j]*(h-a);
            }
            if (!each) continue;
            ++blocks;
            net.start();
            // The network has a source (0), sink (1), one vertex for each
            // label in the block, and a vertex for each contributing layer.
            int id=n+2;
            Amount total=0;
            for (auto &entry:layers) {
                int h=entry.first.first;
                if (a>=h || b<=h) continue;
                auto &I=entry.first.second;
                auto begin=lower_bound(I.begin(),I.end(),a);
                auto middle=lower_bound(begin,I.end(),h);
                if (middle==begin) continue;
                Amount edge=entry.second*(b-a);
                Amount supply=edge*(middle-begin);
                total+=supply;
                net.add(0,id,supply);
                for (auto it=begin;it!=I.end() && *it<b;++it) net.add(id,2+*it,edge);
                ++id;
            }
            require(total==each*(b-a), "block supply");
            for (int i=a;i<b;++i) net.add(2+i,1,each);
            if (!net.fill_all(total)) {
                cerr<<"failed at "<<n<<" ["<<a<<","<<b<<")"<<endl;
                throw runtime_error("unfilled block");
            }
        }
        cout<<"OK "<<n<<" masks "<<masks.size()<<" paths "<<end_paths
            <<" cells "<<cells<<" blocks "<<blocks<<endl;
    }
};
int main() try {
    int count=0;
    while (cin>>ws && cin.peek()!=char_traits<char>::eof()) {
        int p,d;
        require(bool(cin>>p>>d) && 5<=p && p<=7 && d>=0 && d<=2*p, "invalid case");
        require(p==count+5, "wrong parameter order");
        Instance(p,d).check();
        ++count;
    }
    require(count==3 && cin.eof(), "empty or malformed input");
    return 0;
} catch (const exception& e) {
    cerr<<"Input rejected: "<<e.what()<<endl;
    return 1;
}
