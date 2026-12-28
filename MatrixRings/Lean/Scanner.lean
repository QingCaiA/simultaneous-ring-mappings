
import Tables

namespace Eight
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 80000000

noncomputable def pr (e : Arc) := pn e.1 e.2
noncomputable def rv (e : Arc) := mn (jn e.2) e.1
noncomputable def wt (p : ℕ) := if p == jn p then p/27 else if p < jn p then dn p else 1
noncomputable def term (e : Arc) := (wt (pr e) * dn e.1) % 3
noncomputable def sm (h : ℕ) (e : Arc) := an (mn e.1 h) (jn (mn e.2 h))

noncomputable def distinct : List ℕ → Bool
  := List.rec (motive := fun _ => Bool) true (fun a l v => !(l.contains a) && v)

noncomputable def sumOK (l : List ℕ) : Bool :=
  !(l.contains 0) && distinct l && l.all (fun x => l.contains (jn x))

noncomputable def done (l : List Arc) : Bool :=
  ((l.map term).prod % 3 == 2) &&
  (let z := (l.map rv).foldr an 0
   z == jn z) &&
  units.any (fun h => sumOK (l.map (sm h)))


noncomputable def close (l : List Arc) : Bool :=
  distinct (l.map Prod.fst) && distinct (l.map pr) && done l

noncomputable def last (sc : Bool) (x h : ℕ) (ms : List ℕ) (l : List Arc) : Bool :=
  List.casesOn (motive := fun _ => Bool) ms (sc && (h == neg x))
    (fun p ps => ps.isEmpty && (pn h x == p)) && close ((x,h)::l)

noncomputable def advance (sc : Bool) (k x h : ℕ) (ms : List ℕ) (l : List Arc)
    (next : ℕ → ℕ → List ℕ → List Arc → Bool) : Bool :=
  let b := l.headD (0,0)
  let cont := fun y ns =>
    ((x == h) || !(y == b.1)) && (decide (3 ≤ k) || !(y == h)) && next y h ns ((x,y)::l)
  (ms.any fun p => cont (follow x p) (ms.erase p)) ||
  (sc && decide (ms.length ≤ k) && cont (neg x) ms) ||
  (decide (ms.length < k) && units.any fun y =>
    !(x == y) && !(neg x == y) && cont y (pn x y :: ms))

noncomputable def tour (sc : Bool) : ℕ → ℕ → ℕ → List ℕ → List Arc → Bool
  := Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List Arc → Bool) (fun _ _ _ _ => false)
    (fun k next x h ms l =>
  if x = h then
    decide (3 ≤ k+1) &&
    List.casesOn (motive := fun _ => Bool) ms
      (units.any fun z => advance sc k z z [] l next)
      (fun p ps => units.any fun z =>
       let y := follow z p
       next y z ps ((z,y)::l))
  else if k = 0 then last sc x h ms l
  else advance sc k x h ms l next)

noncomputable def seed (sc : Bool) (a b : ℕ) : List Arc :=
  if sc then [(a,b),(56,a),(28,56)] else [(a,b),(28,a)]

noncomputable def start (sc : Bool) (r a b : ℕ) : Bool :=
  let l := seed sc a b
  let ps := l.map pr
  let ms := ps.filter (fun p => !(ps.contains (jn p)))
  distinct (l.map Prod.fst) && distinct (l.map Prod.snd) && distinct ps &&
  l.all (fun e => !(e.1 == e.2) && !(l.contains (e.2,e.1)) &&
    (sc || !(pr e == jn (pr e)))) &&
  tour sc r b 28 ms l

noncomputable def check (ab : Arc) : Bool :=
  !(start false 2 ab.1 ab.2) && !(start false 4 ab.1 ab.2) &&
  !(start true 1 ab.1 ab.2) && !(start true 2 ab.1 ab.2) &&
  !(start true 3 ab.1 ab.2) && !(start true 4 ab.1 ab.2)

end
end Eight
