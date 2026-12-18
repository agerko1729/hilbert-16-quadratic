import CrowdNodeLimit261
import CrowdWindow261
/-! First positive-saddle family for a marked double. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Lobe
open Chambers.Affine Wheel
open SecPair.Base
open CrowdPair
variable {P : SecPair.Base} {s t : ℝ} (w : Lobe P)
include w

theorem post_index (t : ℝ) : det (P.F t) (Wheel.peg 1)<0 := by
  rw [F,SaddleForm.det_left]
  exact mul_neg_of_pos_of_neg (w.norm t) w.post.2
theorem source_index (t : ℝ) : 0<det (P.F t) 0 := by
  rw [F,SaddleForm.det_left];exact mul_pos (w.norm _) w.mark.det
theorem post_unique (t : ℝ) (z : Plane) (hz : vel (P.F t) z=0) (hd : det (P.F t) z<0) : z=Wheel.peg 1 := by
  rw [F,SaddleForm.det_left] at hd
  exact w.solo _ ((w.fixed t z).mp hz) (neg_of_mul_neg_right hd (w.norm t).le).le
omit w in
theorem focal (ht : t∈Ico 0 P.stop) : tr (P.F t) 0^2<4*det (P.F t) 0 := by
  rw [←sub_pos,P.test]
  nlinarith only [P.scale ht.2,mul_nonneg ht.1 P.positive]

def path : CrowdPair.Route where
  F := P.F
  top := P.stop
  cont := SaddleForm.left_cont continuous_const (by unfold B;fun_prop)
  simple := fun t _=>w.unfolds t
  full := fun t _=>w.filled t
  center := fun t _=>w.source_index t
  focus := fun _ ht=>focal ⟨ht.1.le,ht.2⟩
  index := fun t _=>w.post_index t
  solo := fun t _=>w.post_unique t
  saddle := fun t _ => P.saddle t
  rotor := fun _ ht => P.rotates ⟨ht.1.le,ht.2⟩
  trace := fun t ht => (P.mark t).symm ▸ mul_pos ht.1 (by linarith only [w.up])
  good := fun t _ => (w.infinity t).1
  lead := fun t _ => w.leading t
  one := fun t _ => (w.infinity t).2
  turn := fun _ _ _ _ h => w.rising h


theorem shut : ∀ᶠ g in 𝓝 (P.F P.stop),¬∃G,(field g).PeriodicOrbit G ∧ Guard g G := by
  have he := P.test P.stop
  rw [P.topleft,sub_self,mul_zero] at he
  have ht : 0<tr (P.F P.stop) 0 := by rw [P.mark];exact mul_pos P.length (add_pos w.up one_pos)
  exact Wheel.node_avoided (w.unfolds _) (w.infinity _).1 ((w.fixed _ _).mpr w.mark.zero)
    (w.source_index _) ht.ne' (by linarith only [he])

theorem bounded (ht : t∈closure w.path.seen) : t<P.stop := by
  have hu : w.path.seen⊆Iic P.stop := by rintro _ ⟨x,K,h⟩;exact h.ht.2.le
  apply (show t≤P.stop from closure_minimal hu isClosed_Iic ht).lt_of_ne
  intro he
  rw [he] at ht
  obtain ⟨u,⟨x,K,k⟩,hh⟩ := ((mem_closure_iff_frequently.mp ht).and_eventually
    ((w.path.cont.tendsto P.stop).eventually w.shut)).exists
  exact hh ⟨_,k.periodic,k.guard⟩

theorem starts (hf : P.first<0) : w.path.seen.Nonempty := by
  rw [←P.value] at hf
  obtain ⟨R,_,hR⟩ := Hopf.cubic w.mark.zero (SecWeak.origin ..).2.1 w.mark.det hf.ne
  have hc : Tendsto (fun t => (P.F t,(0:Plane))) (𝓝[>] (0:ℝ)) (𝓝 (P.W,0)) := by
    rw [←P.begin]
    exact ((w.path.cont.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), t∈w.path.interval := Ioo_mem_nhdsGT P.length
  obtain ⟨t,ht,h⟩ := (hs.and (hc.eventually (hR 1 one_pos))).exists
  obtain ⟨G,hG,_⟩ := (h (w.path.rotor _ ht).base).2 (mul_neg_of_pos_of_neg (w.path.trace _ ht) hf)
  obtain ⟨x,hx⟩ := w.path.crossing ht hG.1.1.1 hG.1.2.2
  exact ⟨t,x,G,hx⟩

theorem case_one (hf : P.first<0) (hd : 0<P.d) (he : 0≤P.endTrace) : w.path.Works :=
  CrowdPair.Route.sufficient (w.starts hf) fun _ h hp =>
    ⟨w.bounded h,P.stays ⟨hp.le,w.bounded h⟩ hd he⟩

end Chambers.Fence.Crowd.Lobe
