#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using Int = std::int64_t;
bool prime(Int n) {
    if (n < 2 || n % 2 == 0) return n == 2;
    for (Int d = 3; d <= n/d; d += 2) if (n % d == 0) return false;
    return true;
}
int main(int argc, char **argv) {
    Int lim = argc>1 ? std::stoll(argv[1]) : 10000001;
    if (lim > 30000001 || lim < 3) return 2;
    std::vector<std::uint64_t> sigma((lim+1)/2);
    for (Int d=1; d<=lim; d+=2)
        for (Int n=d; n<=lim; n+=2*d) sigma[n/2] += d;
    Int tested=0, exact=0, qprime=0, witnesses=0, direct=0;
    for (Int m=1; m<=lim; m+=2) {
        Int s=sigma[m/2];
        if (m>=5 && (m==5 || m%4==3)) {
            Int p=(m-1)/2;
            if (s>=5*p+3 && (s-3)%p==0 && prime(p)) {
                ++direct; std::cout<<"direct witness "<<p<<" "<<(s-3)/p<<"\n";
            }
        }
        for (Int k=std::max<Int>(5,2*s/m+1); k*(3*m-1)<=8*s-6; ++k) {
            ++tested;
            Int delta=k*m-2*s, rhs=2*s+k-6;
            if (rhs%delta) continue;
            Int q=rhs/delta;
            if (q%2==0 || q<3 || std::gcd(m,q)!=1) continue;
            ++exact;
            if (!prime(q)) continue;
            ++qprime;
            Int p=(m*q-1)/2;
            if (prime(p)) {
                if (k*p+3 != s*(q+1)) return 2;
                ++witnesses;
                std::cout<<"cofactor witness m="<<m<<" q="<<q<<" p="<<p<<" k="<<k<<"\n";
            }
        }
    }
    std::cout<<"m limit "<<lim<<" | (m,k) tested "<<tested<<" | odd coprime q "<<exact<<" | prime q "<<qprime<<" | prime p "<<witnesses<<" | direct hits "<<direct<<"\n";
}
