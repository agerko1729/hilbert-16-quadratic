import AscendDuneRillForbid261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

open FourCycles.Saddle
theorem eq_hot (h:Rest p) (ht:0<p.θ) (hz:Ascend.score p=0) (hx:Cross p (vertex p) x):
    0<deriv (Δ p (vertex p)) x:=by
  have he:p.θ/p.β=p.f p.p:=by
    have ha:=add_pos zero_lt_one h.pos
    have hk:=h.k_pos
    have hb:=h.away
    unfold Ascend.score at hz
    unfold Params.f Params.p
    field_simp
    unfold Params.k at hz ⊢
    linear_combination hz
  by_contra! hn
  obtain ⟨G,_,_,_,hg,_,hr,hv⟩:=Basin.middle_hits hx hn
  obtain ⟨_,_,d,he'⟩:=flights_of_return h.range hg hr
  have hh:=weak_equal_repels h.range (by linarith only [h.left]) h.k_pos h.pole h.away ht he (d.paired h.range)
  rw [he',←Real.exp_zero,Real.exp_le_exp] at hv
  linarith only [hh,hv]
theorem weak_beat (h:Rest p) (ht:0<p.θ) (hx:Cross p (vertex p) x)
    (hf:Boom.Floor p (vertex p)) (he:deriv (Δ p (vertex p)) x=0):
    0<Ascend.score p∧1≤p.A:=by
  have hg:0≤Ascend.score p:=by
    by_contra! hn
    obtain ⟨y,hy,_,hd⟩:=Arch.inner_dip h hn hx.ray.pos
    have hr:=disk_return hx.periodic hx.surrounds hx.zero (horiz p) hx.ray.pos hx.launch_mem
    exact hd.not_ge (hf y hy.1 (fun _ hu=>hr _ ⟨hu.1,hu.2.trans hy.2.le⟩))
  refine ⟨hg.lt_of_ne (fun hq=>(eq_hot h ht hq.symm hx).ne' he),le_of_not_gt (fun hh=>?_)⟩
  have hG:¬Bautin.Sky.Mismatch p:=by
    intro hG
    obtain ⟨G,_,_,_,hS,_,hP,_⟩:=Basin.middle_hits hx he.le
    exact Equal.top_miss h.range hG hP.periodic hS
  have hi:p.p≤p.pStar∨p.k≤2/3:=by
    rcases le_total p.k (2/3) with hk|hk
    · exact .inr hk
    left
    have hb:p.p≤1/2:=(div_le_iff₀ (add_pos zero_lt_one h.pos)).mpr (by linarith only [hh])
    unfold Params.pStar;linarith only [hk,hb]
  have hN:0<gauge p:=(equal_gauge h.toSun h.pole.le h.away ht hG hi).2
  unfold gauge at hN;rw [h.pole] at hN
  unfold Ascend.score at hg
  linarith only [hg,hN]
def Outer (p:Params) (m:Plane) (x:ℝ):=∃R,x<R∧Duets.Stem p m R∧0<Δ p m R
theorem outer (hx:Cross p m x) (hf:Boom.Floor p m)
    (ht:0<p.field.trace m∨(p.field.trace m=0∧0<Chambers.Hopf.first (model p) m)):Outer p m x:=by
  have hr:=disk_return hx.periodic hx.surrounds hx.zero (horiz p) hx.ray.pos hx.launch_mem
  have hg:=enclosed_good hx.surrounds hx.zero
  obtain ⟨L,hL,hv⟩:∃L∈Ioo 0 x,0<Δ p m L:=by
    rcases ht with ht|⟨he,ht⟩
    · obtain ⟨r,hr',hS⟩:=((show ∀ᶠr in 𝓝[>] (0:ℝ),r∈Ioo 0 x from Ioo_mem_nhdsGT hx.ray.pos).and
        ((source_sign hg ht).filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨r,hr',hS (hr _ ⟨hr'.1,hr'.2.le⟩)⟩
    have hd:0<p.field.det m:=by linarith only [hg.2,sq_nonneg (p.field.trace m)]
    exact Basin.positive_test ((evalu ..).symm.trans hx.zero) ((trace ..).symm.trans he) ((determinant ..).symm.trans_gt hd) ht hx.ray.pos
  obtain ⟨R,hu,hh,hS⟩:=Ascend.Last.right_window hx ⟨hL.1,hL.2.le⟩ hv.ne'
  have he:Duets.Stem p m R:=by
    intro u hv
    rcases le_total u x with h|h
    · exact hr _ ⟨hv.1,h⟩
    exact hS _ ⟨hL.2.le.trans h,hv.2⟩
  exact ⟨R,hu,he,(hf R (hx.ray.pos.trans hu) he).lt_of_ne hh.symm⟩

end Stream.Rill
end Chambers.Ascend.Dune
