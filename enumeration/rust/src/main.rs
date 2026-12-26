//! Independent check of the enumeration for nu_3(K_{6,n}). Written from the definition of a book drawing, no code shared with enum6/.
//!
//! Costs: for two types the program really places six a-vertices and two b-vertices on a line and counts alternating pairs of edges on the same page.
//! Search: only sets T are generated in which the element added last has the largest cost in T ("largest element last"). Every multiset T of size n+1
//! with cost <= n(n-1)/2 arises in this way from a multiset of size n with cost <= (n-1)(n-2)/2. Classes under the symmetry group are kept in a hash set of canonical forms.
use std::collections::{BTreeMap, HashMap, HashSet};
const N: usize = 6 * 729;
fn pages(t: usize) -> [u8; 6] { let mut c = t % 729; let mut f = [0u8; 6]; for i in (0..6).rev() { f[i] = (c % 3) as u8; c /= 3; } f }
fn index(g: usize, f: &[u8; 6]) -> usize { let mut c = 0; for i in 0..6 { c = 3 * c + f[i] as usize; } g * 729 + c }
/// number of crossings of the stars at positions p and q (a-vertices at 10, 20, ..., 60)
fn cross(p: i32, f: &[u8; 6], q: i32, h: &[u8; 6]) -> u8 {
    let mut c = 0;
    for i in 0..6 { for j in 0..6 { if i != j && f[i] == h[j] {
        let a = 10 * (i as i32 + 1); let b = 10 * (j as i32 + 1);
        let (x, y) = if a < p { (a, p) } else { (p, a) };
        let inside = |z: i32| x < z && z < y;
        if inside(b) != inside(q) { c += 1; }
    } } }
    c
}
struct M { c: Vec<u8>, g: Vec<Vec<u16>> }
impl M {
    fn new() -> M {
        let f: Vec<[u8; 6]> = (0..N).map(pages).collect();
        let mut c = vec![0u8; N * N];
        for s in 0..N { for t in 0..N {
            let (gs, gt) = ((s / 729) as i32, (t / 729) as i32); // gap g: immediately before a_g, so between 10 g and 10 (g + 1)
            c[s * N + t] = if gs != gt { cross(10 * gs + 5, &f[s], 10 * gt + 5, &f[t]) } else {
                cross(10 * gs + 4, &f[s], 10 * gt + 6, &f[t]).min(cross(10 * gs + 6, &f[s], 10 * gt + 4, &f[t])) };
        } }
        for s in 0..N { for t in 0..s { assert_eq!(c[s * N + t], c[t * N + s]); } }
        // symmetries: rotation of the circle, reflection of the line, permutations of the pages; closed under composition by breadth-first search
        let rot: Vec<u16> = (0..N).map(|t| { let mut h = [0u8; 6]; for i in 0..6 { h[(i + 1) % 6] = f[t][i]; } index((t / 729 + 1) % 6, &h) as u16 }).collect();
        let rfl: Vec<u16> = (0..N).map(|t| { let mut h = [0u8; 6]; for i in 0..6 { h[5 - i] = f[t][i]; } index((6 - t / 729) % 6, &h) as u16 }).collect();
        let sw = |a: u8, b: u8| -> Vec<u16> { (0..N).map(|t| { let mut h = f[t]; for x in h.iter_mut() { if *x == a { *x = b } else if *x == b { *x = a } } index(t / 729, &h) as u16 }).collect() };
        let gens = vec![rot, rfl, sw(0, 1), sw(1, 2)];
        let id: Vec<u16> = (0..N as u16).collect();
        let mut seen: HashSet<Vec<u16>> = HashSet::new(); seen.insert(id.clone()); let mut g = vec![id]; let mut k = 0;
        while k < g.len() { for e in &gens { let p: Vec<u16> = (0..N).map(|t| e[g[k][t] as usize]).collect(); if seen.insert(p.clone()) { g.push(p); } } k += 1; }
        for e in &gens { for s in 0..N { for t in 0..N { assert_eq!(c[e[s] as usize * N + e[t] as usize], c[s * N + t]); } } }
        M { c, g }
    }
    fn canon(&self, v: &[u16]) -> Vec<u16> {
        let mut best: Vec<u16> = Vec::new(); let mut w = vec![0u16; v.len()];
        for p in &self.g { for (x, y) in w.iter_mut().zip(v) { *x = p[*y as usize]; } w.sort_unstable(); if best.is_empty() || w < best { best.clone_from(&w); } }
        best
    }
    fn row(&self, t: u16) -> &[u8] { &self.c[t as usize * N..(t as usize + 1) * N] }
    fn sums(&self, v: &[u16]) -> Vec<u16> { let mut g = vec![0u16; N]; for &t in v { for (x, y) in g.iter_mut().zip(self.row(t)) { *x += *y as u16; } } g }
    fn cost(&self, v: &[u16]) -> i64 { let mut c = 0; for i in 0..v.len() { for j in 0..i { c += self.c[v[i] as usize * N + v[j] as usize] as i64; } } c }
}
struct Good<'a> { m: &'a M, memo: HashMap<[u16; 3], bool> }
impl<'a> Good<'a> {
    fn good(&mut self, k: [u16; 3]) -> bool { let m = self.m; *self.memo.entry(k).or_insert_with(|| { let (a, b, c) = (m.row(k[0]), m.row(k[1]), m.row(k[2])); (0..N).all(|s| a[s] + b[s] + c[s] >= 3) }) }
    /// all good triples in a sorted multiset
    fn triples(&mut self, v: &[u16], first: bool) -> Vec<[u16; 3]> {
        let mut d = v.to_vec(); d.dedup(); let mut out = Vec::new(); let c = &self.m.c;
        for i in 0..d.len() { for j in i + 1..d.len() { if c[d[i] as usize * N + d[j] as usize] == 0 { for l in j + 1..d.len() { if c[d[i] as usize * N + d[l] as usize] == 0 && c[d[j] as usize * N + d[l] as usize] == 0 {
            if self.good([d[i], d[j], d[l]]) { out.push([d[i], d[j], d[l]]); if first { return out; } } } } } } }
        out
    }
}
/// one step: all classes of size n + 1 with cost <= n (n - 1) / 2
fn step(m: &M, cur: &[Vec<u16>], n: usize, last_max: bool) -> (Vec<Vec<u16>>, usize) {
    let bound = (n * (n - 1) / 2) as i64; let nt = 2;
    let parts: Vec<(HashSet<Vec<u16>>, usize)> = std::thread::scope(|sc| { let hs: Vec<_> = (0..nt).map(|id| sc.spawn(move || {
        let mut out: HashSet<Vec<u16>> = HashSet::new(); let mut cand = 0;
        for a in cur.iter().skip(id).step_by(nt) {
            let g = m.sums(a); let c = m.cost(a);
            for s in 0..N { let gs = g[s] as i64; if c + gs <= bound {
                // largest element last: cost of t in T + s is g(t) - C(t,t) + C(t,s)
                if last_max && a.iter().any(|&t| g[t as usize] as i64 - m.c[t as usize * N + t as usize] as i64 + m.c[t as usize * N + s] as i64 > gs) { continue; }
                cand += 1; let mut v = a.clone(); let p = v.partition_point(|&x| (x as usize) < s); v.insert(p, s as u16); out.insert(m.canon(&v));
            } }
        }
        (out, cand) })).collect(); hs.into_iter().map(|h| h.join().unwrap()).collect() });
    let cand = parts.iter().map(|x| x.1).sum(); let mut all: HashSet<Vec<u16>> = HashSet::new(); for (p, _) in parts { all.extend(p); }
    let mut v: Vec<Vec<u16>> = all.into_iter().collect(); v.sort(); (v, cand)
}
fn vv(n: i64) -> i64 { 3 * ((n - 1) * (n - 2) / 6) }
fn write(name: &str, l: &[Vec<u16>]) { let s: String = l.iter().map(|v| v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ") + "\n").collect(); std::fs::write(name, s).unwrap(); }
fn main() {
    let mode = std::env::args().nth(1).unwrap_or("alle".into()); let nmax: usize = std::env::args().nth(2).map(|x| x.parse().unwrap()).unwrap_or(24);
    let m = M::new(); println!("types {}, group {}", N, m.g.len());
    let mut good = Good { m: &m, memo: HashMap::new() };
    let mut cur: Vec<Vec<u16>> = { let s: HashSet<Vec<u16>> = (0..N as u16).map(|t| m.canon(&[t])).collect(); let mut v: Vec<_> = s.into_iter().collect(); v.sort(); v };
    println!("orbits of types {}", cur.len());
    // lists D_n of all classes with cost < V(n), from step 4
    let mut d: BTreeMap<usize, HashSet<Vec<u16>>> = BTreeMap::new(); d.insert(0, HashSet::new()); d.insert(1, HashSet::new());
    for n in 1..nmax {
        let k = n + 1; let (nx, cand) = step(&m, &cur, n, true);
        let mut dist: BTreeMap<i64, (usize, usize)> = BTreeMap::new(); let mut free = Vec::new();
        for v in &nx { let c = m.cost(v); let has = !good.triples(v, true).is_empty(); let e = dist.entry(c).or_default(); e.0 += 1; if !has { e.1 += 1; free.push(v.clone()); } }
        let low = dist.keys().next().copied(); let ds: Vec<String> = dist.iter().map(|(c, x)| format!("{}:{}/{}", c, x.0, x.1)).collect();
        println!("n={} V={} least={:?} classes={} without good triple={} candidates={} | cost:classes/free {}", k, vv(k as i64), low, nx.len(), free.len(), cand, ds.join(" "));
        if mode == "alle" {
            // direct list of all classes with cost < V(n)
            let dn: HashSet<Vec<u16>> = nx.iter().filter(|v| m.cost(v) < vv(k as i64)).cloned().collect(); println!("   |D_{}| = {}", k, dn.len()); write(&format!("alle_{}.txt", k), &nx); d.insert(k, dn); cur = nx;
        } else {
            // step 4: D_n = {T free of good triples with cost < V(n)} + {T' + X : T' in D_{n-3}, X good}
            let mut dn: HashSet<Vec<u16>> = free.iter().filter(|v| m.cost(v) < vv(k as i64)).cloned().collect(); let f0 = dn.len(); let mut tried = 0;
            if k >= 3 { let prev: Vec<Vec<u16>> = d.get(&(k - 3)).map(|s| s.iter().cloned().collect()).unwrap_or_default();
                for t in &prev { let g = m.sums(t); let c = m.cost(t); let lim = vv(k as i64) - 1 - c;
                    // all good triples X with sum of g over X <= lim; every good triple has sum of g at least 3 |T'|
                    for a in 0..N { if g[a] as i64 > lim { continue; } for b in a + 1..N { if m.c[a * N + b] != 0 || (g[a] + g[b]) as i64 > lim { continue; } for e in b + 1..N { if m.c[a * N + e] != 0 || m.c[b * N + e] != 0 || (g[a] + g[b] + g[e]) as i64 > lim { continue; }
                        tried += 1; if good.good([a as u16, b as u16, e as u16]) { let mut v = t.clone(); v.extend([a as u16, b as u16, e as u16]); v.sort(); let v = m.canon(&v); assert!(m.cost(&v) < vv(k as i64)); dn.insert(v); } } } } } }
            println!("   |D_{}| = {} (free {}, triples tried {})", k, dn.len(), f0, tried); write(&format!("frei_{}.txt", k), &free); let mut dl: Vec<_> = dn.iter().cloned().collect(); dl.sort(); write(&format!("D_{}.txt", k), &dl); d.insert(k, dn); cur = free;
            if cur.is_empty() && k >= 22 { println!("no class without a good triple is left at n = {}", k); if k + 1 >= nmax { break; } }
        }
    }
    let ng = good.memo.values().filter(|x| **x).count(); println!("zero triples examined {}, good {}", good.memo.len(), ng);
}
