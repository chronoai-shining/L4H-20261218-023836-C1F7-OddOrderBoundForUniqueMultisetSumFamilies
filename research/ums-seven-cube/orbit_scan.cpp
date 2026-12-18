#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <set>
#include <vector>

namespace {
constexpr int p = 7;
constexpr int order = p * p * p;
using Point = std::array<int, 3>;
using Family = std::vector<int>;
using Reachable = std::array<std::bitset<order>, 9>;
std::array<Point, order> coordinates;
std::array<std::array<int, order>, order> add;
std::array<int, order> minus;

int mod(int value) {
    return (value % p + p) % p;
}
int encode(const Point &v) {
    return mod(v[0]) + p * mod(v[1]) + p*p * mod(v[2]);
}
Point cross(const Point &u, const Point &v) {
    return {u[1]*v[2] - u[2]*v[1], u[2]*v[0] - u[0]*v[2], u[0]*v[1] - u[1]*v[0]};
}
int dot(const Point &u, const Point &v) {
    return u[0]*v[0] + u[1]*v[1] + u[2]*v[2];
}

Family canonical(Family points) {
    std::sort(points.begin(), points.end());
    Family best = points;
    for (int base : points) {
        for (int first : points) {
            if (first == base) continue;
            const auto &a = coordinates[add[first][minus[base]]];
            for (int second : points) {
                if (second == base || second == first) continue;
                const auto &b = coordinates[add[second][minus[base]]];
                const auto ab = cross(a, b);
                for (int third : points) {
                    if (third == base || third == first || third == second) continue;
                    const auto &c = coordinates[add[third][minus[base]]];
                    const int det = mod(dot(ab, c));
                    if (!det) continue;
                    const auto bc = cross(b, c);
                    const auto ca = cross(c, a);
                    int inv = 1;
                    while (mod(det * inv) != 1) ++inv;
                    Family image;
                    for (int point : points) {
                        const auto &v = coordinates[add[point][minus[base]]];
                        image.push_back(encode({inv * dot(v, bc), inv * dot(v, ca), inv * dot(v, ab)}));
                    }
                    std::sort(image.begin(), image.end());
                    best = std::min(best, image);
                }
            }
        }
    }
    return best;
}

Reachable reachable(const Family &points) {
    Reachable sums;
    sums[0].set(0);
    for (int point : points) {
        for (int k = 1; k <= static_cast<int>(points.size())+1; ++k) {
            for (int x = 0; x < order; ++x) {
                if (sums[k-1].test(x)) sums[k].set(add[x][point]);
            }
        }
    }
    return sums;
}
bool extends(const Reachable &sums, int n, int total, int next) {
    if (sums[n+1].test(add[total][next])) return false;
    int remainder = total;
    for (int j = 1; j <= n; ++j) {
        remainder = add[remainder][minus[next]];
        if (sums[n-j].test(remainder)) return false;
    }
    return true;
}
}

int main() {
    for (int i = 0; i < order; ++i) {
        coordinates[i] = {i%p, (i/p)%p, i/(p*p)};
        const auto [x,y,z] = coordinates[i];
        minus[i] = encode({-x,-y,-z});
    }
    for (int i = 0; i < order; ++i) {
        for (int j = 0; j < order; ++j) {
            const auto [x,y,z] = coordinates[i];
            const auto [a,b,c] = coordinates[j];
            add[i][j] = encode({x+a,y+b,z+c});
        }
    }
    std::set<Family> current{{0,1,7,49}};
    for (int size = 4; size <= 8; ++size) {
        std::cerr << size << ' ' << current.size() << '\n';
        for (const Family &family : current) {
            std::cout << size;
            for (int point : family) std::cout << ' ' << point;
            std::cout << '\n';
        }
        if (size == 8) break;
        std::set<Family> next;
        for (const Family &family : current) {
            int total = 0;
            for (int point : family) total = add[total][point];
            const auto sums = reachable(family);
            for (int x = 0; x < order; ++x) {
                if (extends(sums, size, total, x)) {
                    Family extended = family;
                    extended.push_back(x);
                    next.insert(canonical(extended));
                }
            }
        }
        current = std::move(next);
    }
}
