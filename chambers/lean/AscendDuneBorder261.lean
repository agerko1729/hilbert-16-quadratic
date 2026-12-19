import AscendDuneSail261
import AscendDuneSeam261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

namespace Sail
open Equal (Level Sound)
open Shelf (room grade)
open Bautin.Sky.Press (V)
variable {a r s t:ℝ}
def P (c:Params) (y a:ℝ) := (1+y)*Rock.L c y+Equal.skew c y*(a-c.A)-β c a
theorem P_eq (h:Sun c) (ha:0<a) (y:ℝ) : P c y a=Rock.B (line c a) y := by
  rw [P,Rock.B,(zeros h ha).2]
  unfold Rock.L Equal.skew
  change _=(1+y)*(c.C+c.t^2*((1+c.q)*(1-a)*y-c.q*a)/y^2)-_
  ring
theorem velocity (h:Sun c) (ha:room c a≠0) : HasDerivAt (P c y) (Equal.skew c y+β c a/room c a) a := by
  apply (((((hasDerivAt_id' a).sub_const c.A).const_mul (Equal.skew c y)).const_add
    ((1+y)*Rock.L c y)).fun_sub (speed h ha)).congr_deriv
  ring

theorem border (h:Level c) (hr:0<r) (ht:r<a) (ha:room c a≠0) (hs:∀x∈Ico r a,Good (line c x)) :
    ∀y∈Icc (-1) a,y≠0 → Rock.B (line c a) y≤0 := by
  have hh {y} (hy:-1≤y) (hx:y<a) (he:y≠0): Rock.B (line c a) y≤0 := by
    rw [←P_eq h.toSun (hr.trans ht)]
    apply le_of_tendsto ((velocity h.toSun ha).continuousAt.tendsto.mono_left
      (show 𝓝[<] a≤𝓝 a from nhdsWithin_le_nhds))
    filter_upwards [Ioo_mem_nhdsLT ht,Ioo_mem_nhdsLT hx] with w hw hh
    rw [P_eq h.toSun (hr.trans hw.1)]
    exact ((level h (hr.trans hw.1)).sound (hs _ (Ioo_subset_Ico_self hw)) y ⟨hy,hh.1.le⟩ he).le
  intro y hy he
  rcases hy.2.eq_or_lt with rfl|hv
  · apply le_of_tendsto ((Equal.bar he).continuousAt.tendsto.mono_left
      (show 𝓝[<] y≤𝓝 y from nhdsWithin_le_nhds))
    filter_upwards [Ioo_mem_nhdsLT (hr.trans ht)] with w hw
    exact hh (by linarith only [hw.1]) hw.2 hw.1.ne'
  exact hh hy.1 hv he

theorem advance (h:Level c) (hr:0<r) (ht:r<a) (ha:room c a*(c.q*a-c.k)<0)
    (hs:∀x∈Ico r a,Good (line c x)) : Good (line c a) := by
  have hh:=left_ne_zero_of_mul ha.ne
  have hl:=level h (hr.trans ht)
  have hk:=border h hr ht hh hs
  apply hl.good
  intro y hy he
  rcases (hk y hy he).lt_or_eq with hp|hp
  · exact hp
  obtain ⟨hf,hK⟩:=Equal.interior_zero hl hk hy he hp
  change y<a at hf
  have hj:=Equal.balance hl he hp
  rw [hK,mul_zero,sub_zero,(zeros h.toSun (hr.trans ht)).2] at hj
  have hg:0<β c a:=((zeros h.toSun (hr.trans ht)).2 ▸ hl.away)
  change (a-y)*(room c a*Equal.skew c y+β c a)=(c.q*a-c.k)*β c a at hj
  have hw:Equal.skew c y+β c a/room c a<0:=by
    apply neg_of_mul_neg_right (a:=(a-y)*(room c a)^2) _ (by positivity)
    rw [show (a-y)*(room c a)^2*(Equal.skew c y+β c a/room c a)=room c a*((a-y)*(room c a*Equal.skew c y+β c a))
      by field_simp,hj,←mul_assoc]
    exact mul_neg_of_neg_of_pos ha hg
  have hm:=before_pos (velocity h.toSun hh) hw ((P_eq h.toSun (hr.trans ht) y).trans hp)
  obtain ⟨s,⟨hb,hx⟩,hh⟩:=(((show ∀ᶠ s in 𝓝[<] a,s∈Ioo r a from Ioo_mem_nhdsLT ht).and
    (show ∀ᶠ s in 𝓝[<] a,s∈Ioo y a from Ioo_mem_nhdsLT hf)).and hm).exists
  rw [P_eq h.toSun (hr.trans hb.1)] at hh
  exact (hh.not_ge ((level h (hr.trans hb.1)).sound (hs _ (Ioo_subset_Ico_self hb)) y ⟨hy.1,hx.1.le⟩ he).le).elim
end Sail
end Chambers.Ascend.Dune
