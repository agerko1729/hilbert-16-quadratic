import AscendDuneDivot261
import AscendDuneLandfall261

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
variable {l t:ℝ}
theorem Land.square (h:Land f c) (ht:0<t) (hθ:t≤c.θ) (hl:l≤c.A) (hr:0≤hi c)
    (hk:t*(c.A-l)^2≤c.R c.A)
    (he:∀u∈Icc 0 t, Course (Stream.square c l u) → Entry (Stream.square c l u)) :
    Land f (Stream.square c l t):=by
  apply h.advance ht (initial c l) (fun _ _=>(route c l).continuousAt)
  · intro u hu
    have hb:=h.toTrim.shift hl ⟨hu.1,hu.2.trans hθ⟩ ((mul_le_mul_of_nonneg_right hu.2 (sq_nonneg _)).trans hk)
    have hg:=hb.bay (he _ hu hb.toCourse) (hb.toCourse.exit hr)
    exact ⟨hb,hg,h.safe_at (ht.trans_le hθ) (lower c _ hu.1) hg hb.toCourse⟩
  intro u hu
  rw [direction]
  exact sub_pos.mpr (hu.2.trans_le hθ)
theorem Land.mid (h:Land f c) (ht:0<c.θ) (hl:0≤lo c) (hr:0≤hi c):Goal f:=by
  have he:0≤c.R c.A:=by rw [start h.toSun];exact mul_nonneg (neg_nonneg.mpr h.trace) (add_pos zero_lt_one h.pos).le
  have hv:=h.square ht le_rfl le_rfl hr (by simpa using he) (fun _ _ hh=>hh.entry hl)
  exact hv.cross (by rw [direction,sub_self])
def WeakGoal (f:Coeff) := ∃d,Land f d ∧ d.α=0 ∧ 0<d.θ
theorem Land.shortening (h:Land f c) (ht:0<c.θ) (hr:0≤hi c) : Goal f ∨ WeakGoal f :=by
  rcases h.trace.eq_or_lt with ha|ha
  · exact .inr ⟨c,h,ha,ht⟩
  have he:0<c.R c.A:=by rw [start h.toSun];exact mul_pos (neg_pos.mpr ha) (add_pos zero_lt_one h.pos)
  obtain ⟨l,hl⟩:=divot h.good he
  let K:=Rock.K c l
  have hc:K*(c.A-l)^2=c.R c.A:=by rw [mul_comm];exact hl.balance
  have hk:0<K:=pos_of_mul_pos_left (hc.symm ▸ he) (sq_nonneg _)
  have hu (u:ℝ) (hp:0<u) (hh:u≤c.θ) (hd:u≤K) :=
    h.square hp hh hl.small.le hr ((mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans_eq hc)
      (fun v _ hs=>(hl.shift v).entry hs)
  rcases le_or_gt c.θ K with hv|hv
  · exact .inl ((hu c.θ ht le_rfl hv).cross (by rw [direction,sub_self]))
  refine .inr ⟨_,hu K hk hv.le le_rfl,?_,by rw [direction];exact sub_pos.mpr hv⟩
  change -(Stream.square c l K).R c.A/(1+c.A)=0
  rw [impact,hc,sub_self,neg_zero,zero_div]
end Stream

end Chambers.Ascend.Dune
