import SkiesAshWall261
import AscendValeBeacon261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Sycamore
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

theorem falls {g:ℝ→ℝ} (h:deriv g x<0) (he:g x=0):
    (∀ᶠr in 𝓝[>] x,g r<0)∧(∀ᶠr in 𝓝[<] x,0<g r):=by
  simpa only [Pi.neg_apply,neg_pos,neg_lt_zero] using Wheel.rising_sign (u:= -g) (by rw [deriv.neg];exact neg_pos.mpr h) (by simp [he])
theorem invalid (h:Core p m R) (hc:Cross p m x) (he:p.field.trace m<0) (hL:0<L) (hl:L<I) (hi:I<J) (hj:J<R)
    (h₁:0<δ p.field m L) (h₂:δ p.field m I<0) (h₃:0<δ p.field m J):False:=by
  have hg:Larch.Gorge (model p) m L I J R:=by
    constructor
    · unfold Bare;rw [model_field];exact h
    · exact hL
    · exact hl
    · exact hi
    · exact hj
    · rw [model_field];exact h₁
    · rw [model_field];exact h₂
    rw [model_field];exact h₃
  apply hg.absurd
  · rw [model_field];exact enclosed_good hc.surrounds hc.zero
  · rw [model_field];exact horiz p
  rw [model_field];exact he
structure Banked (p:Params) (m:Plane) (I J:ℝ):Prop where
  core:Core p m J
  left:0<I
  ij:I<J
  up:0<δ p.field m I
  sink:p.field.trace m<0
theorem under (h:Under p m I J):Banked p m I J:=⟨h.core,h.left,h.ij,h.up,h.sink⟩
namespace Banked
theorem locate (h:Banked p m I J) (hc:Cross p m x):
    ((x<I∨J<x)∧0≤deriv (δ p.field m) x)∨(x∈Ioo I J∧deriv (δ p.field m) x≤0):=by
  have he:δ p.field m x=0:=sub_eq_zero.mpr hc.fix
  rcases lt_trichotomy x I with hi|rfl|hi
  · refine .inl ⟨.inl hi,le_of_not_gt fun hd=>?_⟩
    obtain ⟨ha,hb⟩:=falls hd he
    obtain ⟨a,ha,ha'⟩:=(ha.and (Ioo_mem_nhdsGT hi)).exists
    obtain ⟨b,hb,hb'⟩:=(hb.and (Ioo_mem_nhdsLT hc.ray.pos)).exists
    exact invalid h.core hc h.sink hb'.1 (hb'.2.trans ha'.1) ha'.2 h.ij hb ha h.up
  · exact (h.up.ne' he).elim
  rcases lt_trichotomy x J with hj|rfl|hj
  · refine .inr ⟨⟨hi,hj⟩,le_of_not_gt fun hd=>?_⟩
    obtain ⟨ha,hb⟩:=Wheel.rising_sign hd he
    obtain ⟨a,ha,ha'⟩:=(ha.and (Ioo_mem_nhdsGT hj)).exists
    obtain ⟨b,hb,hb'⟩:=(hb.and (Ioo_mem_nhdsLT hi)).exists
    exact invalid h.core hc h.sink h.left hb'.1 (hb'.2.trans ha'.1) ha'.2 h.up hb ha
  · exact (h.core.2.2.ne he).elim
  refine .inl ⟨.inr hj,le_of_not_gt fun hd=>?_⟩
  obtain ⟨_,Q,_,_,hx,_,_,hr⟩:=sink_window hc h.sink hc.ray.pos le_rfl
  obtain ⟨ha,hb⟩:=falls hd he
  obtain ⟨a,ha,ha'⟩:=(ha.and (Ioo_mem_nhdsGT hx)).exists
  obtain ⟨b,hb,hb'⟩:=(hb.and (Ioo_mem_nhdsLT hj)).exists
  have hh:Core p m a:=⟨hc.ray.pos.trans ha'.1,fun t ht=>hr t ⟨ht.1,ht.2.trans ha'.2.le⟩,ha⟩
  exact invalid hh hc h.sink h.left h.ij hb'.1 (hb'.2.trans ha'.1) h.up h.core.2.2 hb
end Banked
end Chambers.Skies.Median.Haven.Sycamore