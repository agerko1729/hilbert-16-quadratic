import SctPrepare261
import SctProject261

/-! Strict rotations approximating the rectangular shear.
    All directions stay regular up to nodality. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
open Chambers.Affine Node Wheel
variable {P : Base} {e t s : ℝ}

def pair (p : Base×ℝ) := p.1.stop p.2
theorem cont_pair (h : P.Valid) : ContinuousAt pair (P,e) := by
  unfold pair stop
  have hc : Continuous (fun x : Base×ℝ => x.1.C x.2) := by unfold C z;fun_prop
  exact continuousAt_const.div (hc.continuousAt (x:=(P,e))) (h.length e).ne'
theorem cont_trial (t : ℝ) : Continuous (fun p : Base×ℝ => p.1.F p.2 t) := by
  have h := contF.comp (show Continuous (fun p : Base×ℝ => (p.1,p.2,t)) by fun_prop)
  simpa only [Function.comp_def] using h

structure Aim (P : Base) (e : ℝ) : Prop where
  valid : P.Valid
  pos : 0<e
  speed : e<1+P.k+P.z^2
  signed : ∀ t∈Icc 0 (P.stop e), Sector (P.F e t)

theorem Valid.aim (h : P.Valid) :
    ∀ᶠ x : Base×ℝ in 𝓝 (P,0), x.1.Valid → 0<x.2 → Aim x.1 x.2 := by
  have ht : ∀ᶠ x : Base×ℝ in 𝓝 (P,0), ∀ t∈Icc 0 (P.stop 0+1), Sector (x.1.F x.2 t) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hc : Continuous (fun y : (Base×ℝ)×ℝ => y.1.1.F y.1.2 y.2) := by
      have h := contF.comp (show Continuous (fun y : (Base×ℝ)×ℝ => (y.1.1,y.1.2,y.2)) by fun_prop)
      simpa only [Function.comp_def] using h
    exact (hc.tendsto ((P,0),t)).eventually ((h.sector ht.1).near (h.sector ht.1).infty.1)
  have hs : Continuous (fun x : Base×ℝ => 1+x.1.k+x.1.z^2-x.2) := by unfold k z d a;fun_prop
  have hv : 0<1+P.k+P.z^2-0 := by linarith only [h.slope,sq_nonneg P.z]
  filter_upwards [ht,(cont_pair (e:=0) h).eventually_lt_const (lt_add_one _),
    (hs.continuousAt (x:=(P,0))).eventually_const_lt hv] with x ht hs hv h₁ h₂
  exact ⟨h₁,h₂,sub_pos.mp hv,fun t hu => ht t ⟨hu.1,hu.2.trans hs.le⟩⟩

namespace Aim
variable (w : P.Aim e)
include w

def path : Route where
  F := P.F e
  top := P.stop e
  cont := P.continuousF e
  sole := fun t _ => w.valid.sole w.pos.le t
  saddle := fun t _ => P.saddle e t
  rotor := fun _ ht => w.valid.rotor ⟨ht.1.le,ht.2⟩
  trace := fun t ht => (P.mark e t).symm ▸ mul_pos ht.1 (by have := w.pos; positivity)
  good := fun t ht => (w.signed _ (Ioo_subset_Icc_self ht)).infty.1
  lead := fun t _ => w.valid.leading w.pos.le t
  sector := fun t ht => w.signed t (Ioo_subset_Icc_self ht)
  turn := fun _ _ _ _ h => P.rising w.pos h

theorem bounded (ht : t∈closure w.path.seen) : t<P.stop e := by
  have hu : w.path.seen⊆Iic (P.stop e) := by
    rintro _ ⟨x,K,h⟩;exact h.ht.2.le
  apply (show t≤P.stop e from closure_minimal hu isClosed_Iic ht).lt_of_ne
  intro he
  rw [he] at ht
  have hi := (w.signed _ (right_mem_Icc.mpr (w.valid.size e).le)).infty.1
  have h := (w.valid.nodal w.pos.le).near hi (w.valid.sole w.pos.le _).simple
  obtain ⟨u,⟨x,K,k⟩,hh⟩ := ((mem_closure_iff_frequently.mp ht).and_eventually
    ((w.path.cont.tendsto (P.stop e)).eventually h)).exists
  obtain ⟨z,T,hz,_⟩ := k.lift
  exact hh.2.2.1 _ _ hz

theorem starts (hf : P.first<0) : w.path.seen.Nonempty := by
  rw [←P.value] at hf
  have hm := SecWeak.origin P.a P.b (-P.h) (-P.d)
  obtain ⟨R,_,hR⟩ := Hopf.cubic hm.1 hm.2.1 (hm.2.2.symm ▸ zero_lt_one) hf.ne
  have hc : Tendsto (fun t => (P.F e t,(0:Plane))) (𝓝[>] (0:ℝ)) (𝓝 (P.W,0)) := by
    rw [←P.start e]
    exact ((w.path.cont.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), t∈w.path.interval := Ioo_mem_nhdsGT (w.valid.size e)
  obtain ⟨t,ht,h⟩ := (hs.and (hc.eventually (hR 1 one_pos))).exists
  obtain ⟨G,hG,_⟩ := (h (P.origin _ _)).2 (mul_neg_of_pos_of_neg (w.path.trace _ ht) hf)
  obtain ⟨x,hx⟩ := w.path.crossing ht hG.1.1.1
  exact ⟨t,x,G,hx⟩

theorem grow : StrictMono (fun t => tr (P.F e t) (peg 1)) := by
  intro t u ht
  simp only [flow]
  exact add_lt_add_right (mul_lt_mul_of_pos_right ht (sub_pos.mpr w.speed)) _

theorem above (ht : t∈w.path.seen) (hp : 0<tr (P.F e t) (peg 1)) : w.path.Works := by
  have hsub : w.path.seen⊆Icc 0 (P.stop e) := by
    rintro _ ⟨x,K,h⟩;exact ⟨h.ht.1.le,h.ht.2.le⟩
  have hc := isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_Icc)
  obtain ⟨u,hu,hm⟩ := hc.exists_isGreatest ⟨t,subset_closure ht⟩
  have he := hm (subset_closure ht)
  obtain ⟨x,K,h⟩ := ht
  exact Route.projection ⟨h.ht.1.trans_le he,w.bounded hu⟩ (hp.trans_le (w.grow.monotone he))
    hu (fun _ h => hm (subset_closure h))

theorem lower (hf : P.first<0) (hd : 0≤P.d) : w.path.Works := by
  obtain ⟨t,x,K,h⟩ := w.starts hf
  apply w.above ⟨x,K,h⟩
  rw [flow]
  exact add_pos_of_nonneg_of_pos hd (mul_pos h.ht.1 (sub_pos.mpr w.speed))

end Aim
end Chambers.Sct.Base
