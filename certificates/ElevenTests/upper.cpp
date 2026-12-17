// An upper bound for eleven adaptive quantitative tests on two defectives.
// Standalone C++17. The numerical premises are the rectangle upper tables
// in bounds.txt. All price inequalities are proved afresh on each run.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using List = vector<int>;
using Wide = int64_t;
using Shape = pair<int,int>;
constexpr int V[] = {1,3,9,27,81,243,729,2187,6561,19683};
constexpr int Q = 1000000;
void check(bool ok) { if (!ok) throw runtime_error("verification failed"); }

List bound[10], sizeOf[9];
vector<Shape> rect[9];
int indexOf[9][257][257];
bool fits(int k,int a,int b) {
    if (a < b) swap(a,b);
    return b == 0 || (b < int(bound[k].size()) && a <= bound[k][b]);
}
void regions(istream& in) {
    for (int k=0;k<=9;++k) {
        int r,t;
        check(bool(in>>r>>t) && r==k && t>=1 && t<=100);
        bound[k].push_back(0);
        for (int b=1;b<=t;++b) {
            int a;
            check(bool(in>>a) && a>=b && a<=(1<<k));
            if (b==1) check(a==(1<<k));
            else check(a<=bound[k].back());
            bound[k].push_back(a);
        }
        if (k==9) break;
        rect[k].push_back({0,0}); sizeOf[k].push_back(0);
        for (int a=1;a<=(1<<k);++a)
            for (int b=1;b<=a;++b) if (fits(k,a,b)) {
                int i=int(rect[k].size());
                indexOf[k][a][b]=indexOf[k][b][a]=i;
                rect[k].push_back({a,b}); sizeOf[k].push_back(a*b);
            }
    }
    string token;
    check(!(in>>token) && rect[3].size()==19);
}
// If N items are searchable, both parts of the opening are searchable
// separately with one fewer test, as is their cross rectangle.
int onePopulation() {
    int m=2;
    for (int k=0;k<=9;++k) {
        int last=m;
        for (int a=1;a<=last;++a)
            for (int b=1;b<=a;++b) if (fits(k,a,b)) m=max(m,a+b);
        cout<<"One population, "<<k+1<<" tests, at most "<<m<<".\n";
    }
    return m;
}

struct Cut { int a,b,c,d; };  // a,b are pure. c and d together are mixed.
vector<vector<Cut>> splits[9];
vector<Cut> divide(int k,int x,int y) {
    int h=k-1;
    check(0<=h && h<=8 && 0<=x && x<=256 && 0<=y && y<=256);
    vector<Cut> out;
    for (int i=0;2*i<=x;++i) for (int j=0;j<=y;++j) {
        if (2*i==x && 2*j>y) continue;
        if (!(fits(h,i,j) && fits(h,x-i,y-j) &&
              fits(h,i,y-j) && fits(h,x-i,j))) continue;
        if (i*(y-j)+(x-i)*j>V[h]) continue;
        auto& id=indexOf[h];
        out.push_back({id[i][j],id[x-i][y-j],id[i][y-j],id[x-i][j]});
    }
    return out;
}
int area(int k,const List& s) {
    int total=0;
    for (int i:s) total+=sizeOf[k][i];
    return total;
}
void trim(List& s) {
    s.erase(remove_if(s.begin(),s.end(),[](int i){return i<=1;}),s.end());
    sort(s.begin(),s.end());
}
// This small recursion supplies the base price caps and removes some
// impossible mixed pairs. Dropping isolated edges can only help.
map<List,bool> known[6];
bool small(int k,List s) {
    if (area(k,s)>V[k]) return false;
    trim(s);
    if (s.size()<2) return true;
    auto pos=known[k].find(s);
    if (pos!=known[k].end()) return pos->second;
    check(k>0);
    List left,right,both;
    auto choose=[&](auto& self,size_t j)->bool {
        if (j==s.size())
            return small(k-1,left)&&small(k-1,right)&&small(k-1,both);
        for (Cut z:splits[k][s[j]]) {
            both.push_back(z.c); both.push_back(z.d);
            for (int f=0;f<=int(j>0 && z.a!=z.b);++f) {
                if (f) swap(z.a,z.b);
                left.push_back(z.a); right.push_back(z.b);
                if (area(k-1,left)<=V[k-1] && area(k-1,right)<=V[k-1] &&
                    area(k-1,both)<=V[k-1] && self(self,j+1)) return true;
                left.pop_back(); right.pop_back();
            }
            both.pop_back(); both.pop_back();
        }
        return false;
    };
    return known[k][s]=choose(choose,0);
}
vector<List> base;
void extend(List& s,int next,int room) {
    if (!small(3,s)) return;
    base.push_back(s);
    base.back().insert(base.back().end(),room,1);
    for (int i=next;i<int(rect[3].size());++i) {
        if (sizeOf[3][i]>room) continue;
        s.push_back(i);
        extend(s,i,room-sizeOf[3][i]);
        s.pop_back();
    }
}

struct Price {
    Wide cap=0;
    vector<Wide> w;
    Wide cost(Cut z,const Price& mixed) const {
        return w[z.a]+w[z.b]+mixed.w[z.c]+mixed.w[z.d];
    }
};
vector<Price> raw[9];
vector<List> pay[9];  // columns of normalized price lists, indexed by shape
int units(Wide n,Wide cap) {
    if (!cap) { check(!n); return 0; }
    return int(min<Wide>(n,cap)*Q/cap);
}
void readPrices(istream& in) {
    List s;
    extend(s,2,27);
    int blocks;
    check(bool(in>>blocks) && 1<=blocks && blocks<=128);
    for (int i=0;i<32*blocks;++i) {
        Price p;
        p.w.resize(19);
        for (int j=1;j<=18;++j) {
            auto& x=p.w[j];
            check(bool(in>>x) && 0<=x && x<=100000000);
        }
        for (const auto& v:base) {
            Wide t=0;
            for (int j:v) t+=p.w[j];
            p.cap=max(t,p.cap);
        }
        raw[3].push_back(std::move(p));
    }
    string token;
    check(!(in>>token));
    cout<<base.size()<<" three-test lists and "<<blocks<<" price trees.\n";
}
bool pairFits(int k,int a,int b) {
    const auto& x=pay[k][a]; const auto& y=pay[k][b];
    for (size_t j=0;j<x.size();++j) if (x[j]+y[j]>Q) return false;
    return true;
}
void prepare(istream& in) {
    for (int k=1;k<=8;++k) {
        splits[k].resize(rect[k].size());
        for (int i=1;i<int(rect[k].size());++i) {
            auto [a,b]=rect[k][i];
            for (Cut z:divide(k,a,b)) {
                if (k>=4 && k<=6 && !small(k-1,{z.c,z.d})) continue;
                if (k==8 && !pairFits(7,z.c,z.d)) continue;
                splits[k][i].push_back(z);
            }
            check(!splits[k][i].empty());
        }
        if (k==3) readPrices(in);
        if (k<=3) continue;
        auto& prev=raw[k-1];
        check(prev.size()%2==0);
        for (size_t j=0;j<prev.size();j+=2) {
            const auto& x=prev[j]; const auto& y=prev[j+1];
            Price p;
            p.cap=2*x.cap+y.cap; p.w.push_back(0);
            for (size_t i=1;i<rect[k].size();++i) {
                Wide low=INT64_MAX;
                for (Cut z:splits[k][i]) low=min(low,x.cost(z,y));
                check(low>=0 && low<=Wide(V[k])*100000000);
                p.w.push_back(low);
            }
            raw[k].push_back(std::move(p));
        }
        set<List> columns;
        List col;
        for (int a:sizeOf[k]) col.push_back(units(a,V[k]));
        columns.insert(col);
        for (const Price& p:raw[k]) {
            col.clear();
            for (Wide x:p.w) col.push_back(units(x,p.cap));
            columns.insert(col);
        }
        pay[k].resize(rect[k].size());
        for (const List& t:columns)
            for (size_t i=0;i<t.size();++i) pay[k][i].push_back(t[i]);
        cout<<k<<" tests, "<<rect[k].size()-1<<" shapes, "<<columns.size()
            <<" distinct normalized inequalities.\n";
    }
}

// The answer 1 to each of the first three tests leaves four rectangles.
// Failed pure siblings may also discard an opening. The later checks only
// need the unordered list in this one history.
using Four=array<int,4>;
struct Step {
    Cut z;
    List cost;
};
struct Nine {
    List low;
    vector<Step> choices;
};
map<Shape,Nine> ninth;
const Nine& nextNine(int x,int y) {
    if (x<y) swap(x,y);
    auto [it,added]=ninth.try_emplace({x,y});
    Nine& out=it->second;
    if (added) {
        size_t d=pay[8][0].size();
        out.low.assign(d,Q+1);
        for (Cut z:divide(9,x,y)) {
            if (!pairFits(8,z.c,z.d)) continue;
            List t(d);
            for (size_t j=0;j<d;++j) {
                t[j]=pay[8][z.c][j]+pay[8][z.d][j];
                out.low[j]=min(out.low[j],t[j]);
            }
            out.choices.push_back({z,std::move(t)});
        }
    }
    return out;
}
bool together(const List& x,const List& y) {
    for (size_t j=0;j<x.size();++j) if (x[j]+y[j]>Q) return false;
    return true;
}
set<Four> roots(int n,int limit) {
    set<Four> out;
    Wide count=0,pairs=0;
    for (int x=limit;2*x>=n;--x) {
        int y=n-x;
        Wide before=pairs;
        for (int i=0;2*i<=x;++i) for (int j=0;j<=y;++j) {
            if (2*i==x && 2*j>y) continue;
            if (!(fits(9,i,j) && fits(9,i,y-j) &&
                  fits(9,x-i,j) && fits(9,x-i,y-j))) continue;
            ++count;
            check(i>0 && x>i && j>0 && y>j);
            const auto& l=nextNine(i,y-j);
            const auto& r=nextNine(x-i,j);
            if (!together(l.low,r.low)) continue;
            for (const auto& p:l.choices) {
                if (!together(p.cost,r.low)) continue;
                for (const auto& q:r.choices) {
                    if (!together(p.cost,q.cost)) continue;
                    auto u=p.z, v=q.z;
                    auto works=[&](int a,int b) {
                        return pairFits(8,u.a,a)&&pairFits(8,u.b,b);
                    };
                    if (!works(v.a,v.b) && !works(v.b,v.a)) continue;
                    Four f={u.c,u.d,v.c,v.d};
                    sort(f.begin(),f.end());
                    check(f[0]>1);
                    out.insert(f);
                    ++pairs;
                }
            }
        }
        if (pairs!=before)
            cout<<"Opening "<<x<<" + "<<y<<", "<<pairs-before<<" cut pairs.\n";
    }
    cout<<count<<" second cuts, "<<pairs<<" third-cut pairs, "
        <<out.size()<<" distinct lists after 111."<<endl;
    return out;
}

// For five to seven tests we use the same recursion on lists of rectangles.
// A partial cut gives three sorts of additive lower bounds. The two pure
// costs are averaged so these bounds do not depend on their orientation.
struct Option {
    Cut z;
    List w;
};
struct Catalog {
    List least;
    vector<Option> choices;
};
vector<Catalog> menu[9];
void catalogs(const set<Four>& initial) {
    // At eight tests only the shapes that occur after 111 are needed.
    set<int> used;
    for (Four v:initial) used.insert(v.begin(),v.end());
    for (int k=5;k<=8;++k) {
        const auto& t=pay[k-1];
        int d=int(t[0].size());
        int e=k>=7 ? int(raw[k].size()) : min(16,int(raw[k].size()));
        menu[k].resize(rect[k].size());
        for (int r=1;r<int(rect[k].size());++r) {
            if (k==8 && !used.count(r)) continue;
            Catalog& m=menu[k][r];
            m.least.assign(2*d+e,2*Q);
            for (Cut z:splits[k][r]) {
                if (!pairFits(k-1,z.c,z.d)) continue;
                List w(2*d+e);
                for (int j=0;j<d;++j) {
                    w[j]=t[z.c][j]+t[z.d][j];
                    w[d+j]=(t[z.a][j]+t[z.b][j])/2;
                }
                for (int j=0;j<e;++j) {
                    const auto& v=raw[k-1];
                    w[2*d+j]=units(v[2*j].cost(z,v[2*j+1]),raw[k][j].cap);
                }
                for (size_t j=0;j<w.size();++j) m.least[j]=min(m.least[j],w[j]);
                m.choices.push_back({z,std::move(w)});
            }
        }
    }
}
bool within(int k,const List& s) {
    const auto& t=pay[k];
    for (size_t j=0;j<t[0].size();++j) {
        int sum=0;
        for (int r:s) sum+=t[r][j];
        if (sum>Q) return false;
    }
    return true;
}
struct Hash {
    size_t operator()(const List& a) const {
        uint64_t x=1;
        for (int r:a) x=(x^uint64_t(r))*1099511628211ULL;
        return size_t(x);
    }
};
struct Filter {
    // For an upper bound, true means only "still possible". A work limit
    // always returns true. No unresolved search can cause an exclusion.
    int stop,limit[8]{};
    Wide examined[8]{},unfinished[8]{};
    unordered_map<List,bool,Hash> memo[8];
    Filter(int h,int n7,int n6,int n5) : stop(h) {
        limit[7]=n7; limit[6]=n6; limit[5]=n5;
    }
    bool accepts(int k,List s) {
        if (area(k,s)>V[k]) return false;
        trim(s);
        if (s.size()<=1) return true;
        if (k<stop) return within(k,s);
        auto& cache=memo[k];
        auto it=cache.find(s);
        if (it!=cache.end()) return it->second;
        ++examined[k];
        bool result=tryCuts(k,s);
        if (cache.size()>400000) cache.clear();
        cache.emplace(std::move(s),result);
        return result;
    }
    bool tryCuts(int k,List s) {
        int n=int(s.size());
        sort(s.begin(),s.end(),[&](int x,int y){return sizeOf[k][x]>sizeOf[k][y];});
        const auto& m=menu[k];
        int d=int(m[s[0]].least.size());
        vector<List> low(n+1,List(d));
        for (int i=n-1;i>=0;--i) {
            const List& z=m[s[i]].least;
            for (int j=0;j<d;++j) {
                low[i][j]=low[i+1][j]+z[j];
                if (low[i][j]>Q) return false;
            }
        }
        int pivot=int(max_element(low[0].begin(),low[0].end())-low[0].begin());
        vector<vector<const Option*>> choices(n);
        for (int i=0;i<n;++i) {
            const Catalog& r=m[s[i]];
            List room(d);
            for (int j=0;j<d;++j) room[j]=Q-low[0][j]+r.least[j];
            for (auto& u:r.choices) {
                int j=0;
                while (j<d && u.w[j]<=room[j]) ++j;
                if (j==d) choices[i].push_back(&u);
            }
            if (choices[i].empty()) return false;
            sort(choices[i].begin(),choices[i].end(),
                [&](auto x,auto y){return x->w[pivot]<y->w[pivot];});
        }
        List a(n),b(n),c(2*n);
        auto flip=[&](auto& self,int i)->bool {
            if (i==n) {
                if (!within(k-1,a) || !within(k-1,b)) return false;
                return k==stop || (accepts(k-1,a)&&accepts(k-1,b));
            }
            if (self(self,i+1)) return true;
            if (a[i]==b[i]) return false;
            swap(a[i],b[i]);
            bool ok=self(self,i+1);
            swap(a[i],b[i]);
            return ok;
        };
        int work=0;
        vector<List> cost(n+1,List(d));
        auto place=[&](auto& self,int i)->bool {
            if (i==n) {
                if (!flip(flip,1)) return false;
                return k==stop || accepts(k-1,c);
            }
            const List& old=cost[i]; List& now=cost[i+1];
            const List& rest=low[i+1];
            for (auto u:choices[i]) {
                if (old[pivot]+u->w[pivot]+rest[pivot]>Q) break;
                if (++work>limit[k]) {++unfinished[k]; return true;}
                int j=0;
                for (;j<d;++j) {
                    now[j]=old[j]+u->w[j];
                    if (now[j]+rest[j]>Q) break;
                }
                if (j<d) continue;
                auto z=u->z;
                a[i]=z.a; b[i]=z.b; c[2*i]=z.c; c[2*i+1]=z.d;
                if (self(self,i+1)) return true;
            }
            return false;
        };
        return place(place,0);
    }
};

// Each list at eight tests has four entries. Enumerate a pair of cuts at
// a time. For the chosen price tree, the two pure and one mixed resource
// limits at seven tests form a box. The total unused charge cannot exceed
// the slack between their sum and the four individual minimum charges.
struct Leg {
    Cut z;
    Wide x,y,t;
    Wide sum() const {return x+y+t;}
};
struct Pair {
    Wide x,y,t;
    Cut first,second;
};
struct Audit {
    Filter quick{6,32000,1100,0}, deep{5,2500000,250000,30000};
    Wide branches=0,again=0;
    List a=List(4), b=List(4), c=List(8);
    int tight=0;
    bool affordable(int j) const {
        const auto& w=pay[7];
        int x=0,y=0,t=0;
        for (int i=0;i<4;++i) {
            x+=w[a[i]][j]; y+=w[b[i]][j];
            t+=w[c[i*2]][j]+w[c[i*2+1]][j];
        }
        return max({x,y,t})<=Q;
    }
    bool test(const Pair& l,const Pair& r) {
        int i=0;
        for (Cut z:{l.first,l.second,r.first,r.second}) {
            a[i]=z.a; b[i]=z.b; c[2*i]=z.c; c[2*i+1]=z.d;
            ++i;
        }
        if (!affordable(tight)) return false;
        for (int j=0;j<int(pay[7][0].size());++j)
            if (!affordable(j)) { tight=j; return false; }
        ++branches;
        // Try the more heavily charged pure child first.
        auto score=[&](const List& s) {
            int top=0;
            for (int j=0;j<int(pay[7][0].size());++j) {
                int w=0;
                for (int r:s) w+=pay[7][r][j];
                top=max(top,w);
            }
            return top;
        };
        if (score(a)<score(b)) a.swap(b);
        auto pass=[&](Filter& f) {
            return f.accepts(7,a)&&f.accepts(7,b)&&f.accepts(7,c);
        };
        if (!pass(quick)) return false;
        ++again;
        return pass(deep);
    }

    bool survives(Four ids) {
        sort(ids.begin(),ids.end(),[](int x,int y){return sizeOf[8][x]>sizeOf[8][y];});
        int d=int(menu[8][ids[0]].least.size());
        List cost(d);
        for (int id:ids) for (int j=0;j<d;++j) {
            cost[j]+=menu[8][id].least[j];
            if (cost[j]>Q) return false;
        }
        int best=-1,which=-1;
        for (int j=0;j<int(raw[8].size());++j) {
            const auto& u=raw[8][j];
            if (u.cap==0) continue;
            Wide charge=0;
            for (int r:ids) charge+=u.w[r];
            if (charge>u.cap) return false;
            int value=units(charge,u.cap);
            if (value>best) { which=j; best=value; }
        }
        check(which>=0);
        const auto& p=raw[7][2*which]; const auto& m=raw[7][2*which+1];
        Wide full=2*p.cap+m.cap;
        array<Wide,4> minimum;
        array<vector<Leg>,4> side;
        Wide slack=full;
        for (int i=0;i<4;++i) {
            const auto& cat=menu[8][ids[i]];
            List left(d);
            for (int j=0;j<d;++j) left[j]=Q-cost[j]+cat.least[j];
            minimum[i]=INT64_MAX;
            for (const auto& opt:cat.choices) {
                int j=0;
                while (j<d && opt.w[j]<=left[j]) ++j;
                if (j!=d) continue;
                auto z=opt.z;
                for (int flip=0;flip<=int(i>0 && z.a!=z.b);++flip) {
                    if (flip) swap(z.a,z.b);
                    Leg u{z,p.w[z.a],p.w[z.b],m.w[z.c]+m.w[z.d]};
                    minimum[i]=min(minimum[i],u.sum());
                    side[i].push_back(u);
                }
            }
            if (minimum[i]>slack) return false;
            slack-=minimum[i];
            sort(side[i].begin(),side[i].end(),
                 [](const Leg& u,const Leg& v){return u.sum()<v.sum();});
        }
        auto eachPair=[&](int i,auto use)->bool {
            Wide upper=slack+minimum[i]+minimum[i+1];
            for (auto& u:side[i]) {
                if (u.sum()>minimum[i]+slack) break;
                for (auto& v:side[i+1]) {
                    if (u.sum()+v.sum()>upper) break;
                    Pair w{u.x+v.x,u.y+v.y,u.t+v.t,u.z,v.z};
                    if (w.x<=p.cap && w.y<=p.cap && w.t<=m.cap && use(w))
                        return true;
                }
            }
            return false;
        };
        // A box coordinate can miss its cap by at most slack. Index the
        // second pair in bins strictly wider than this permitted interval.
        Wide width=max(slack+1,full/144+1);
        Wide nx=p.cap/width+1,nt=m.cap/width+1;
        auto index=[&](Wide x,Wide y,Wide t){return (t*nx+y)*nx+x;};
        vector<int> head(nx*nx*nt,-1);
        struct Entry { Pair w; int next; };
        vector<Entry> list;
        eachPair(2,[&](Pair r){
            int& start=head[index(r.x/width,r.y/width,r.t/width)];
            check(list.size()<size_t(INT32_MAX));
            list.push_back({r,start});
            start=int(list.size())-1;
            return false;
        });
        auto floorBin=[&](Wide x){return max<Wide>(0,x-slack)/width;};
        return eachPair(0,[&](Pair l){
            Wide x=p.cap-l.x,y=p.cap-l.y,t=m.cap-l.t;
            for (Wide u=floorBin(x);u<=x/width;++u)
                for (Wide v=floorBin(y);v<=y/width;++v)
                    for (Wide h=floorBin(t);h<=t/width;++h)
                        for (int j=head[index(u,v,h)];j!=-1;j=list[j].next) {
                            const auto& r=list[j].w;
                            if (r.x<=x && r.y<=y && r.t<=t && test(l,r)) return true;
                        }
            return false;
        });
    }
};

int main(int argc,char** argv) {
    check(argc==3);
    ifstream in(argv[1]),cost(argv[2]);
    check(bool(in)&&bool(cost));
    regions(in);
    int m=onePopulation();
    check(m==192);
    prepare(cost);
    auto initial=roots(330,m);
    ninth.clear();
    catalogs(initial);
    Audit audit;
    int done=0;
    for (Four ids:initial) {
        if (audit.survives(ids)) {
            cout<<"Inconclusive at";
            for (int r:ids) cout<<" "<<rect[8][r].first<<"x"<<rect[8][r].second;
            cout<<endl;
            return 1;
        }
        if (++done%500==0)
            cout<<"Rejected "<<done<<" of "<<initial.size()<<" lists."<<endl;
    }
    cout<<"Rejected all "<<done<<" lists. "<<audit.branches
        <<" cuts passed the seven-test price check.\n";
    cout<<"The deeper filter handled "<<audit.again<<" cuts.\n";
    cout<<"EXCLUDED 330 items in eleven tests."<<endl;
    return 0;
}
