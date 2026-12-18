// Compute weighted lower bounds on deficits. Optional C++17 implementation.
// The Python verifier supplies only singleton inputs and checks all proof records.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;
using Price = int64_t;
using Code = uint64_t;
constexpr int Height = 24, Budget = 47;
using Scores = array<Price, Budget + 1>;
using Block = pair<int, int>;
using Profile = vector<Block>;
using Cut = array<int, 3>;
constexpr Price infinity = Price(1) << 60;
int H, K;
Code code[Height + 1][3] = {};
Scores single[Height + 1], stars[Height + 1];
unordered_map<Code, Scores> table;

void check(bool b) {
    if (!b)
        throw runtime_error("failed projection check");
}

// Mixed radix for small heights. At most one block has height > H/2.
// Its height and weight together form one final digit.
void inputs() {
    check(1 <= H && H <= Height && 1 <= K && K <= Budget);
    Code place = 1;
    for (int r = 1; r <= H; ++r) {
        for (int w = 1; w <= 2; ++w) {
            if (r <= H / 2) {
                int base = H / r + 1;
                code[r][w] = place;
                check(place <= numeric_limits<Code>::max() / base);
                place *= base;
            } else {
                int digit = 2 * (r - H / 2 - 1) + w;
                check(place <= numeric_limits<Code>::max() / (digit + 1));
                code[r][w] = place * digit;
            }
        }
        for (int k = 0; k <= K; ++k) {
            Price value;
            if (k <= 9 || r <= 8) {
                check(bool(cin >> value));
                check(0 <= value && value <= (Price(1) << k));
                single[r][k] = value;
            }
            Price coeff = 1;
            for (int j = 0; (1 << j) < r && j <= k; ++j) {
                stars[r][k] += (r - (1 << j)) * coeff;
                coeff = coeff * (k - j) / (j + 1);
            }
        }
    }
    string excess;
    check(!(cin >> excess));
}

void save(const Profile &p, const Scores &a) {
    Code id = 0;
    int sum = 0;
    for (auto [r, w] : p) {
        sum += w;
        id += code[r][w];
    }
    check(table.emplace(id, a).second);
    cout << p.size();
    for (auto [r, w] : p)
        cout << ' ' << r << ' ' << w;
    for (int t = 0; t <= K; ++t) {
        check(0 <= a[t] && a[t] <= sum * (Price(1) << t));
        cout << ' ' << a[t];
    }
    cout << '\n';
}

struct Work {
    const Profile &p;
    int n, sum = 0, doubled = 0, keep = 0;
    bool uniform;
    Scores other{}, best{}, partition{}, peak{};
    vector<Cut> split;
    vector<int> selected;
    explicit Work(const Profile &profile) : p(profile), n(int(p.size())), selected(n) {
        best.fill(infinity);
        partition.fill(infinity);
        for (auto [r, w] : p) {
            sum += w;
            doubled += w == 2;
            if (r == 1)
                keep = max(keep, w);
        }
        uniform = doubled == n;
        split.reserve(n);
    }

    // Distribute exactly w units on each piece. For repeated identical
    // cuts the two lists of allocations may be sorted independently.
    void assignments(int pos, Code x, Code y, Code z, int left, int right, const int *times,
                     int count) {
        if (pos == int(split.size())) {
            const auto &a = table.at(x), &b = table.at(y), &c = table.at(z);
            for (int j = 0; j < count; ++j) {
                int t = times[j];
                peak[t] = max(peak[t], a[t - 1] + b[t - 1] + c[t - 1]);
            }
            return;
        }
        auto [r, s, w] = split[pos];
        bool repeated = pos && split[pos] == split[pos - 1];
        int todo[Budget];
        for (int i = repeated ? left : 0; i <= w; ++i) {
            for (int j = repeated ? right : 0; j <= w; ++j) {
                int m = 0;
                for (int u = 0; u < count; ++u) {
                    int t = times[u];
                    if (peak[t] < best[t])
                        todo[m++] = t;
                }
                if (!m)
                    return;
                assignments(pos + 1, x + code[r][i], y + code[s][j],
                            z + code[s][w - i] + code[r][w - j], i, j, todo, m);
            }
        }
    }

    void price() {
        Code x = 0, y = 0, mixed = 0, old = 0;
        split.clear();
        for (int i = 0; i < n; ++i) {
            auto [r, w] = p[i];
            int a = selected[i], b = r - a;
            if (a && b)
                split.push_back({a, b, w});
            else {
                (a ? x : y) += code[r][w];
                old += code[r][w];
            }
            mixed += code[a][w] + code[b][w];
        }
        if (split.empty()) {
            if (x && y) {
                const auto &a = table.at(x), &b = table.at(y);
                for (int t = 1; t <= K; ++t)
                    partition[t] = min(partition[t], a[t - 1] + b[t - 1]);
            }
            return;
        }
        const auto &a = table.at(x), &b = table.at(y), &c = table.at(mixed);
        int times[Budget], count = 0;
        for (int t = 1; t <= K; ++t) {
            peak[t] = max(other[t], a[t - 1] + b[t - 1] + c[t - 1]);
            if (peak[t] < best[t])
                times[count++] = t;
        }
        if (count)
            assignments(0, x, y, old, 0, 0, times, count);
        for (int j = 0; j < count; ++j) {
            int t = times[j];
            best[t] = min(best[t], peak[t]);
        }
    }

    // Sort choices within groups of indistinguishable blocks. Either
    // this cut or its complement takes at most half of the first block.
    void rows(int pos) {
        if (pos == n) {
            price();
            return;
        }
        int r = p[pos].first;
        int low = pos && p[pos - 1] == p[pos] ? selected[pos - 1] : 0;
        int high = pos ? r : r / 2;
        for (int j = low; j <= high; ++j) {
            selected[pos] = j;
            rows(pos + 1);
        }
    }

    Scores solve() {
        Scores out{};
        if (p[0].first == 1) {
            for (int t = 0; t <= K; ++t)
                out[t] = stars[n][t] + stars[doubled][t];
        } else if (n == 1 && p[0].first <= 8) {
            for (int t = 0; t <= K; ++t)
                out[t] = p[0].second * single[p[0].first][t];
        } else {
            if (!uniform) {
                Code all = 0, focus = 0;
                for (auto [r, w] : p) {
                    all += code[r][1];
                    if (w == 2)
                        focus += code[r][1];
                }
                for (int t = 0; t <= K; ++t)
                    other[t] = table.at(all)[t] + table.at(focus)[t];
            }
            rows(0);
            out[0] = sum - keep;
            for (int t = 1; t <= K; ++t) {
                check(best[t] != infinity);
                Price wait = out[t - 1] + min(out[t - 1], partition[t]);
                out[t] = max(other[t], min(wait, best[t]));
                if (uniform)
                    out[t] += out[t] % 2;
                if (n == 1 && t <= 9)
                    out[t] = p[0].second * single[p[0].first][t];
            }
        }
        return out;
    }
};

vector<Profile> profiles;
void build(int room, bool two, Profile &p) {
    if (two)
        profiles.push_back(p);
    Block last = p.empty() ? Block{room, 2} : p.back();
    for (int r = 1; r <= min(last.first, room); ++r) {
        for (int w = 1; w <= 2; ++w) {
            if (Block{r, w} > last)
                continue;
            p.emplace_back(r, w);
            build(room - r, two || w == 2, p);
            p.pop_back();
        }
    }
}
tuple<int, int, bool> order(const Profile &p) {
    int rows = 0;
    bool mixture = false;
    for (auto [r, w] : p) {
        rows += r;
        mixture = mixture || w == 1;
    }
    return {rows, -int(p.size()), mixture};
}
int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    check(argc == 3);
    H = stoi(argv[1]);
    K = stoi(argv[2]);
    inputs();
    Profile empty;
    build(H, false, empty);
    sort(profiles.begin(), profiles.end(),
         [](const Profile &a, const Profile &b) { return order(a) < order(b); });
    table.reserve(profiles.size() * 2 + 1);
    save(empty, Scores{});
    for (const Profile &p : profiles) {
        Work work(p);
        Scores a = work.solve();
        save(p, a);
        if (work.uniform) {
            Profile unit = p;
            for (auto &b : unit)
                b.second = 1;
            for (int t = 0; t <= K; ++t) {
                check(a[t] % 2 == 0);
                a[t] /= 2;
            }
            save(unit, a);
        }
    }
    return 0;
}
