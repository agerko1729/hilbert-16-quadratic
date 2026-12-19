import AscendDuneHome261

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

namespace Equal
open Shelf (room)
def skew (c:Params) (y:ℝ) := -((1+y)*c.t^2*((1+c.q)*y+c.q))/y^2
theorem Level.C (h:Level c) : c.C= -c.t^2*(c.q*(1+c.q)/c.k) := by
  have he:=h.tie
  unfold Params.θ at he
  rw [eq_neg_of_add_eq_zero_left he]
  have hk:=h.toSun.k_pos
  have hq:=h.left
  unfold Params.t;field_simp
theorem mark (h:Level c) : Rock.L c c.A=c.t^2*(1/c.A-(1+c.q)/c.k) := by
  have hk:=h.toSun.k_pos
  have ha:=h.pos
  unfold Rock.L
  rw [h.C]
  field_simp
  unfold Params.k;ring
theorem bar (hy:y≠0) : HasDerivAt (Rock.B c) (Rock.K c y) y := by
  have hv:=hasDerivAt_id' y
  have hr:=(((hv.const_mul ((1+c.q)*(1-c.A))).sub_const (c.q*c.A)).const_mul (c.t^2)).fun_div
    (hv.fun_pow 2) (pow_ne_zero _ hy)
  apply ((((hv.const_add 1).fun_mul (hr.const_add c.C)).sub_const c.β)).congr_deriv
  unfold Rock.K Rock.L Rock.H;norm_num;left;field_simp;ring

theorem balance (h:Level c) (hy:y≠0) (he:Rock.B c y=0) :
    (c.A-y)*(room c c.A*skew c y+c.β)=(c.q*c.A-c.k)*c.β-(1+y)*y*Rock.K c y := by
  have hk:=h.toSun.k_pos
  rw [←sub_eq_zero.mp he]
  unfold skew room Rock.K Rock.L Rock.H
  rw [h.C];field_simp
  unfold Params.k;ring

theorem wall (h:Level c) (he:Rock.B c c.A=0) : Rock.K c c.A<0 := by
  have hp:0<c.A:=h.pos
  have hh:0<Rock.L c c.A := pos_of_mul_pos_right ((sub_eq_zero.mp he).trans_gt h.away)
    (add_pos zero_lt_one hp).le
  rw [mark h] at hh
  have hv:0<1/c.A-(1+c.q)/c.k :=pos_of_mul_pos_right hh (sq_nonneg _)
  have hd := (div_lt_div_iff₀ h.toSun.k_pos hp).mp (sub_pos.mp hv)
  have hg:c.q*c.A-c.k<0:=by linarith only [hp,hd]
  have hu:=balance h hp.ne' he
  have hr:(1+c.A)*c.A*Rock.K c c.A<0:=by linarith only [hu,mul_neg_of_neg_of_pos hg h.away]
  exact neg_of_mul_neg_right hr (by positivity)

theorem interior_zero (h:Level c) (hs:∀y∈Icc (-1) c.A,y≠0→Rock.B c y≤0)
    (hr:y∈Icc (-1) c.A) (hy:y≠0) (he:Rock.B c y=0) : y<c.A ∧ Rock.K c y=0:=by
  have hf:=bar (c:=c) hy
  have hl:-1<y:=lt_of_le_of_ne hr.1 (by
    intro hn;rw [←hn] at he;simp [Rock.B,h.away.ne'] at he)
  rcases hr.2.eq_or_lt with rfl|hv
  · have hd:=before_pos hf (wall h he) he
    obtain ⟨t,ht,hv⟩ := ((show ∀ᶠ t in 𝓝[<] c.A,t∈Ioo 0 c.A from Ioo_mem_nhdsLT h.pos).and hd).exists
    exact ((hs _ ⟨by linarith only [ht.1],ht.2.le⟩ ht.1.ne').not_gt hv).elim
  refine ⟨hv,?_⟩
  have hm:IsLocalMax (Rock.B c) y:=by
    filter_upwards [Ioo_mem_nhds hl hv,eventually_ne_nhds hy] with w hw hh
    exact he ▸ hs w (Ioo_subset_Icc_self hw) hh
  exact hm.hasDerivAt_eq_zero hf
end Equal
end Chambers.Ascend.Dune
