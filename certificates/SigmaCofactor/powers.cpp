#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using Int = std::int64_t;

bool prime(Int n) {
    if (n < 2 || !(n&1)) return n == 2;
    for (Int t = 3; t <= n/t; t += 2) if (!(n%t)) return false;
    return true;
}

int main(int argc, char** argv) {
    Int lim = argc>1 ? std::stoll(argv[1]) : 300001;
    if (lim > 30000001 || lim < 3) return 2;
    std::vector<std::uint64_t> sigma((lim+1)/2);
    for (Int d=1; d<=lim; d+=2)
        for (Int n=d; n<=lim; n+=2*d) sigma[n/2] += d;
    // For retained (m,q), mq² <= 1+2|S-3m|q+2m|3-S|.
    // As m divides neither term in general, keep the exact integer inequality.
    std::vector<Int> primes;
    for (Int q=3;;q+=2) {
        // A bound valid anywhere in the requested interval, from the maximum
        // computed S and q>=1. The quadratic inequality step below is sharper.
        if (prime(q)) primes.push_back(q);
        if (q*q > 100*lim+20000 && q>100) break;
    }
    Int pairs=0, checked=0, survivors=0, hits=0;
    for (Int m=3; m<=lim; m+=2) {
        Int s=sigma[m/2];
        if (3*s <= 5*m) continue;
        // Confirm that the prime table is long enough for this m. The bound
        // below is monotone once m*q > |S-3m|.
        Int last=primes.back(), b=std::abs(s-3*m), c=m*std::abs(3-s);
        if (m*last<=b || m*last*last<=2*b*last+2*c+1) return 3;
        for (Int q:primes) {
            if (m*q>b && m*q*q>1+2*b*q+2*c) break;
            if (2*s*q<=5*m*(q-1)) break; // s*q/(q-1)/m decreases
            if (m%q==0) continue;
            Int defect=(s-3*m)*q+m*(3-s);
            if (!defect) continue; // ruled out by the Lean proof
            Int bound=std::abs(defect);
            ++pairs;
            Int power=q*q, series=1+q+power;
            while (power<=(2*bound+1)/m) {
                Int p=(m*power-1)/2;
                ++checked;
                if (defect%p==0 && s*series>=5*p+3 && (s*series-3)%p==0) {
                    ++survivors;
                    if (prime(p)) {
                        ++hits;
                        std::cout<<"witness m="<<m<<" q="<<q<<" q^a="<<power<<" p="<<p<<" k="<<(s*series-3)/p<<"\n";
                    }
                }
                if (power>(2*bound+1)/m/q) break;
                power*=q;
                series+=power;
            }
        }
    }
    std::cout<<"cofactors through "<<lim<<" | candidate pairs "<<pairs<<" | prime powers checked "<<checked<<" | integral multipliers before primality test "<<survivors<<" | hits "<<hits<<"\n";
}
