import AscendDuneGladeRigid261
import AscendDuneRillGuard261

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
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index
open Dune.Stream (lo D₁ E₁)
local notation "Φ"=>Stream.P
open Stream.Rill (total)
variable {P:Positive.Profile}

open FourCycles.Saddle
def net (p:Params) (y:ℝ):=p.β/(1+y)+p.α/(y-p.A)
theorem net_bound (h:Sun p) (hp:0≤p.α) (hl:0<y) (hy:y<p.A) (hv:0<net p y):
    net p y ≤ Gap p ∧ y*total p<p.A*Gap p:=by
  have ha:=h.pos
  have hm:=sub_pos.mpr hy
  have hn:0<1+y:=by positivity
  have he:net p y*((1+y)*(p.A-y))=p.A*Gap p-y*total p:=by
    have ht:=sub_ne_zero.mpr hy.ne
    unfold net Gap total; field_simp;ring
  have hw:=sub_pos.mp (he.symm.trans_gt (mul_pos hv (mul_pos hn hm)))
  refine ⟨?_,hw⟩
  have hd:net p y*(1+y)≤Gap p:=by
    apply le_of_mul_le_mul_right _ hm
    rw [mul_assoc,he]
    have hq:Gap p≤total p:=by unfold Gap total;linarith only [hp,div_nonneg hp ha.le]
    linarith only [mul_le_mul_of_nonneg_left hq hl.le]
  linarith only [hd,mul_pos hv hl]
theorem same (h:Sun p) {l n:ℝ} (w:One.Pair p l n) (he:Saddle.W p l=Saddle.W p n):
    -p.θ*(S p n-S p l)+S p n*net p n=S p l*net p l:=by
  have hs:S p l<S p n:=Real.rpow_lt_rpow w.pos.le (w.lower.trans w.upper) h.k_pos
  have hh:=w.gap h.range h.left h.k_pos
  rw [he,sub_self] at hh
  have hg:=(mul_eq_zero.mp hh.symm).resolve_left (sub_pos.mpr hs).ne'
  unfold One.dividedGap Saddle.D Saddle.T at hg
  have hp:=sub_pos.mpr hs
  field_simp at hg
  unfold net Saddle.J Saddle.pole at *
  linear_combination hg
theorem estimate (h:Rail p P):
    ∃l,0<l∧ l*total p<p.A*Gap p∧S p p.A< (1+Gap p/(-p.θ))*S p l:=by
  obtain ⟨s⟩:=h.flight
  obtain ⟨x,hx,he⟩:=s.common.equal_force
  obtain ⟨hl,hlA,hl'⟩:=s.left _ ⟨hx.1,hx.2.le.trans (min_le_right _ _)⟩
  obtain ⟨hAn,hn'⟩:=s.right _ ⟨hx.1,hx.2.le.trans (min_le_left _ _)⟩
  let l:=s.l x
  let n:=s.n x
  let w:One.Pair p l n:=⟨hl,hlA,hAn,hl'.trans hn'.symm⟩
  have ha:=h.left
  have hk:0<p.k:=sub_pos.mpr h.right
  let a:Sun p:=⟨h.pos,h.left,h.right,(le_add_of_nonneg_right (by positivity)).trans_lt h.theta,h.contrast⟩
  have ht:=neg_pos.mpr h.theta
  have hh:=same a w he.symm
  have hv:S p p.A<S p n:=Real.rpow_lt_rpow a.pos.le hAn a.k_pos
  have hu:S p l<S p p.A:=Real.rpow_lt_rpow hl.le hlA a.k_pos
  have hL:=S_pos p w.pos
  have hN:=S_pos p w.high
  have hα:=One.sink_residue h.repr h.sink
  have hβ:=h.toCold.beta
  have h₀:0<net p n:=add_pos (div_pos hβ (add_pos zero_lt_one w.high)) (div_pos hα (sub_pos.mpr hAn))
  have hg:0<net p l:=pos_of_mul_pos_right (hh.symm.trans_gt
    (add_pos (mul_pos ht (sub_pos.mpr (hu.trans hv))) (mul_pos hN h₀))) hL.le
  obtain ⟨h₁,h₂⟩:=net_bound a hα.le hl hlA hg
  refine ⟨l,hl,h₂,?_⟩
  apply lt_of_mul_lt_mul_right _ ht.le
  linarith only [hh,mul_lt_mul_of_pos_left hv ht,mul_pos hN h₀,mul_le_mul_of_nonneg_left h₁ hL.le,
    congrArg (S p l*·) (div_mul_cancel₀ (Gap p) ht.ne')]

end Glade

end Chambers.Ascend.Dune
