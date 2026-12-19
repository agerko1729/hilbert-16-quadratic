import SpringRate261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
open Chambers.Affine
namespace Slope
variable {r:ℝ} {z:Plane}
variable (h:Dock f p M N m) (hr:Ray p r)
theorem lasts (b:Book v) (h:passage v=0) (hp:0≤pace v) (hv:0<(Book.V v).2):b.density (b.τ v)≤1:=by
  let n:=b.N (0,1)
  have hh (u:ℝ) (hu:u∈uIcc 0 (b.τ v)):HasDerivAt (fun t=>b.density t*n t) 0 u:=by
    rw [uIcc_of_le b.pos.le] at hu
    apply ((b.dweight hu).fun_mul (b.raw (0,1) hu)).congr_deriv
    simp [Book.W,vel,hom,Affine.wedge];ring
  have he:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f':=fun _:ℝ=>0) hh intervalIntegrable_const
  have hf:=b.dates (0,1) h
  change n (b.τ v)-n 0=pace v*(Book.V v).2 at hf
  have h₁:n 0≤n (b.τ v):=sub_nonneg.mp (hf.symm ▸ mul_nonneg hp hv.le)
  have h₂:0<n 0:=hv.trans_eq b.ordinate.symm
  rw [intervalIntegral.integral_zero,b.startWeight,one_mul] at he
  by_contra! hn
  linarith only [he,h₁,mul_lt_mul_of_pos_right hn (h₂.trans_le h₁)]
def logwall (p:Raw) (r:ℝ) (m z:Plane):=
  tall p m r*Real.log z.2+(spin p m*side p r m/beta p r)*Real.log (side p r z)
include hr in
theorem dlog {z:ℝ→Plane} (hg:HasDerivAt z ((field p.make).eval (z t)) t)
    (hy:0<(z t).2) (ha:0<side p r (z t)):
    HasDerivAt (logwall p r m ∘ z) (total p r m (z t)-Chambers.det p.make m*tr p.make (z t)) t:=by
  rw [field_eval] at hg
  have hx:HasDerivAt (fun t=>(z t).1) (vel p.make (z t)).1 t:=hg.fst
  have hv:HasDerivAt (fun t=>(z t).2) (vel p.make (z t)).2 t:=hg.snd
  have hu:HasDerivAt (side p r ∘ z) (beta p r*feeMain p r (z t)) t:=
    (((hx.sub (hv.const_mul r)).const_mul (beta p r)).sub_const (p.d*r+p.e))
  apply (((hv.log hy.ne').const_mul (tall p m r)).fun_add
    ((hu.log ha.ne').const_mul (spin p m*side p r m/beta p r))).congr_deriv
  have he:=hr.2.2
  unfold total;dsimp only [comp_apply];field_simp;ring
include h hr in
theorem dry (hz:Red p m x G):False:=by
  let v:=((p.make,m),x)
  have he: (field p.make).eval m=0:=(field_eval ..).trans h.zero
  let b:Book v:=(Surge.Fold.booked he hz.hit.1).some
  have hb (t:ℝ):0<b.density t:=Real.exp_pos _
  let J:=fun t=>Chambers.det p.make m*Real.log (b.density t)-logwall p r m (b.run t)
  have hh (t:ℝ) (ht:t∈Icc 0 (b.τ v)):0<deriv J t ∧ ContinuousAt J t:=by
    have hu:=around h hr hz.orbit (contain b hz.orbit hz.peg ht)
    have hd:=dlog (m:=m) hr (b.dz ht) hu.1 hu.2.1
    have hx:HasDerivAt J (-total p r m (b.run t)) t:=by
      apply ((((b.dweight ht).log (hb t).ne').const_mul (Chambers.det p.make m)).fun_sub hd).congr_deriv
      rw [mul_div_cancel_left₀ _ (hb t).ne'];dsimp [v];ring
    exact ⟨hx.deriv.symm ▸ neg_pos.mpr (worth h hr hu.1 hu.2.1 hu.2.2),hx.continuousAt⟩
  have hk:StrictMonoOn J (Icc 0 (b.τ v)):=strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun _ ht=>(hh _ ht).2.continuousWithinAt) (fun _ ht=>(hh _ (interior_subset ht)).1)
  have ht:=hk (left_mem_Icc.mpr b.pos.le) (right_mem_Icc.mpr b.pos.le) b.pos
  unfold J at ht
  rw [b.startWeight,Real.log_one,mul_zero,b.beginRun,b.stopRun hz.hit.2,sub_lt_sub_iff_right] at ht
  have ha:=lasts b hz.hit.2 ((Surge.speed he hz.hit.1).symm ▸ hz.up) (rising h.zero h.up hz.hit.1.pos)
  exact ht.not_ge (mul_nonpos_of_nonneg_of_nonpos h.pos.le (Real.log_nonpos (hb _).le ha))
end Slope
end Chambers.Rock.Spring