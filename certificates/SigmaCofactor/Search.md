# Exhaustive cofactor search for A246914

For every **odd cofactor** 1 ≤ m ≤ 30,000,001, these two exhaustive integer searches found no prime p and multiplier k ≥ 5 with 2p+1 = m q^a, q prime, a ≥ 1, gcd(m,q) = 1 and σ(2p+1) = pk+3. The programs use ordinary C++ arithmetic. The underlying identities and the nonvanishing claim are proved in the accompanying Lean files. The size bound applies to the cofactor, so p can exceed the search limit.

Both programs compute S = σ(m) by adding each odd divisor to every odd multiple. Here q is necessarily odd. At m=1, the sum of the powers through q^a is strictly less than 2q^a, whereas pk+3 is at least 5p+3 > 2(2p+1).

* For a=1, (km−2S)q=2S+k−6. The right side is positive, so k>2S/m. Since q≥3, rearranging gives k(3m−1)≤8S−6. The first program exhausts this interval for each m and reconstructs q exactly. It also directly checks every prime p with 2p+1 within the sieve.
* For a≥2, D=(S−3m)q+m(3−S) is a nonzero multiple of p. Thus mq²≤2|S−3m|q+2m|3−S|+1. After the quadratic difference starts increasing, this bound gives a stopping rule for q. The program separately verifies that its prime table passes that stopping point for every retained m. Also σ(mq^a)<Sq·q^a/(q−1) and σ(mq^a)≥5p+3>(5/2)mq^a, so the abundance condition excludes any q with 2Sq≤5m(q−1). For the remaining primes, the program iterates all powers with mq^a≤2|D|+1 and checks the original equation.

Compile each program with a C++17 compiler and run it with the single argument 30000001. Both were also run with GCC undefined-behavior sanitization and fail-fast recovery disabled.

| Search | Reproducible output |
|---|---:|
| Exponent one, cofactor/multiplier pairs | 179,258 |
| Giving an odd coprime integral q≥3 | 0 |
| Direct check within the sieve, counterexamples | 0 |
| Repeated exponents, candidate cofactor/prime pairs | 73,300 |
| Repeated exponents, individual powers examined | 123,063 |
| Giving an integral multiplier after the divisibility and size tests | 0 |
