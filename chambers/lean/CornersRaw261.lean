import CornersFrame261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Corners
open Chambers.Affine
variable {f:Coeff} {m z:Plane} {G:Set Plane}
open Offset (Raw)
open Ascend (alternate_raw rawOf spec_raw score_down)
variable {n:ℕ}
variable {p:Raw}

structure Found (n:ℕ) (p:Raw) (m:Plane):Prop where
  reg:p.make∈U
  zero:vel p.make m=0
  source:0<tr p.make m
  count:sizes p.make m=((n:ℕ∞),(n:ℕ∞))
  upper:0<m.2
  left:-(1/2)<p.q
  right:p.q<0
  least:0≤(Tests.chart p).score

theorem downward (p:Raw):(Tests.down p).make=reflect p.make:=by
  funext i
  fin_cases i <;>simp [Tests.down,Raw.make,reflect]
theorem extract (hf:(f,m)∈Lane n) (ha:leadingTag f= -2) (hn:0<n):
    ∃ p a,Found n p a ∧ JoinedIn U f (reflect p.make):=by
  obtain ⟨p,a,h,hj,hq,hk,ht⟩:=least_direct hf ha
  have hh:=Tests.map_down p
  let b:=act Tests.my a+0
  have hy:0<b.2:=by
    have hv:=h.2.2.1 (1,0) (by simp)
    simp [wedge,act,jac,Raw.make] at hv
    simpa [b,act,Tests.my] using hv
  have hm:a∈(field p.make).marks:=by
    change ((field p.make).nest a).Nonempty
    by_contra! he
    have hh:((field p.make).nest a).encard=n:=congrArg Prod.snd h.2.2.2
    rw [he,encard_empty] at hh
    have hn':0<(n:ℕ∞):=by exact_mod_cast hn
    exact hn'.ne hh
  have hu:=h.1.2
  rw [Tests.spec] at hm
  change 0<tr p.make a at hu
  rw [←field_trace,Tests.spec] at hu
  have hne:=(Tests.chart p).half_ne hm hu.ne' ht
  refine ⟨Tests.down p,b,⟨hh.regular.mpr h.2.1,(hh.forward a).trans (by rw [h.1.1,act_zero]),
    (hh.eigenvalues a).1.symm ▸ h.1.2,(hh.sizes_eq a).symm.trans h.2.2.2,hy,lt_of_le_of_ne hq hne.symm,hk,
    ht.trans_eq (score_down p).symm⟩,?_⟩
  rwa [downward,reflect_twice]
end Chambers.Corners