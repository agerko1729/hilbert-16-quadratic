import AscendDuneDriftwood261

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
open Duets (Limits Free Stem)
variable {R : ℝ}

namespace Stream
variable {t:ℝ}
def sway (c:Params) (t:ℝ) : Params:={c with C:=c.C-t,e:=c.e-t}
namespace Sway
@[simp] theorem initial (c:Params):sway c 0=c:=by simp [sway]
theorem direction (c:Params) (t:ℝ):(sway c t).θ=c.θ-t:=by
  unfold sway Params.θ Params.k;dsimp;ring
theorem impact (c:Params) (t y:ℝ):(sway c t).R y=c.R y-t*y*(1+y):=by
  unfold sway Params.R Params.xNull;dsimp;ring
theorem lower (c:Params) (ht:0≤t) : Lower c (sway c t):=by
  refine ⟨rfl,rfl,?_⟩
  intro y hy
  dsimp [sway];linarith only [show 0≤t*y*(1+y) by positivity]
theorem shift (h:Sun c) (t:ℝ) :
    (sway c t).α=c.α+c.A*t ∧ (sway c t).β=c.β:=by
  have ha:=h.pos
  unfold Params.α Params.β
  rw [impact,impact]
  simp only [sway];constructor <;> field_simp <;> ring
theorem moved (h:Trim c) (hv:1≤c.A) (ht:t∈Icc 0 c.θ) (hs:c.A*t≤ -c.α) :
    Trim (sway c t):=by
  have hc:=direction c t
  have hn:0≤(sway c t).θ:=by rw [hc];exact sub_nonneg.mpr ht.2
  have hr:=sun h.toSun (sway c t) rfl rfl (sub_le_self _ ht.1) hn
  obtain ⟨ha,hb⟩:=shift h.toSun t
  refine ⟨⟨hr,hn,by rw [ha];linarith only [hs],?_⟩,fun hi=>(hv.not_gt hi).elim⟩
  rw [hc,ha,hb];change (c.θ-t)*(1+c.A)<_
  linarith only [h.margin,ht.1,mul_nonneg h.pos.le ht.1]
theorem route (c:Params):Continuous (fun t=>codeP (sway c t)):=by
  dsimp [Shelf.code,sway,Ascend.height,base,Ascend.ceiling,Params.t];fun_prop
end Sway
theorem Land.rear_test (h:Land f c):Exit c:=by
  have ha:=h.pos
  have hb:=h.away
  unfold Params.β at hb
  have hv:0<c.R (-1):=(div_pos_iff_of_pos_right (by positivity)).mp hb
  intro y hy ht
  rcases hy.eq_or_lt with rfl|hr
  · exact hv
  exact Dune.rise h.good.pure ht hr hv.le
theorem Land.sway (h:Land f c) (ht:0<t) (hθ:t≤c.θ) (hv:1≤c.A) (hk:c.A*t≤ -c.α) :
    Land f (Stream.sway c t):=by
  apply h.advance ht (Sway.initial c) (fun _ _=>(Sway.route c).continuousAt)
  · intro u hu
    have hb:=Sway.moved h.toTrim hv ⟨hu.1,hu.2.trans hθ⟩ ((mul_le_mul_of_nonneg_left hu.2 h.pos.le).trans hk)
    have hr:Exit (Stream.sway c u):=by
      intro y hy hy'
      rw [Sway.impact]
      exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hu.1 hy'.le)
        (by linarith only [hy])).trans_lt (h.rear_test _ hy hy'))
    have hg:=hb.bay (hb.toCourse.entry (wide hb.toSun hv)) hr
    exact ⟨hb,hg,h.safe_at (ht.trans_le hθ) (Sway.lower c hu.1) hg hb.toCourse⟩
  intro u hu
  rw [Sway.direction]
  exact sub_pos.mpr (hu.2.trans_le hθ)
theorem Land.reduction (h:Land f c) : Goal f ∨ WeakGoal f :=by
  rcases h.turn.eq_or_lt with ht|ht
  · exact .inl (h.cross ht.symm)
  rcases le_or_gt 0 (hi c) with hv|hv
  · exact h.shortening ht hv
  have hh:1≤c.A:=le_of_not_gt fun hn=>hv.not_ge (tight h.toSun hn.le)
  rcases h.trace.eq_or_lt with ha|ha
  · exact .inr ⟨c,h,ha,ht⟩
  let K:= -c.α/c.A
  have hc:c.A*K= -c.α:=mul_div_cancel₀ _ h.pos.ne'
  have hk:0<K:=div_pos (neg_pos.mpr ha) h.pos
  have hu (u:ℝ) (hp:0<u) (hh':u≤c.θ) (hd:u≤K) :=
    h.sway hp hh' hh ((mul_le_mul_of_nonneg_left hd h.pos.le).trans_eq hc)
  rcases le_or_gt c.θ K with hv|hv
  · exact .inl ((hu c.θ ht le_rfl hv).cross (by rw [Sway.direction,sub_self]))
  refine .inr ⟨_,hu K hk hv.le le_rfl,?_,by rw [Sway.direction];exact sub_pos.mpr hv⟩
  rw [(Sway.shift h.toSun K).1,hc,add_neg_cancel]
end Stream

end Chambers.Ascend.Dune
