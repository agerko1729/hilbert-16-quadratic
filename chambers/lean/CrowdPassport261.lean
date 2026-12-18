import CrowdWalk261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Node.Elliptic (F M reachTime)
open Node (Factored)
variable {f : Coeff} {a b t : ℝ} {s : Plane}

theorem venture_of (hf : f∈U) (hp : profile f=(1,1,2,1)) (hd : b^2<4*a)
    (hh : Factored f a b) (hr : Wheel.Rotor f) (ht : 0<tr f 0) (hc : (sizes f 0).2=1) :
    ∃s,Venture a b f s := by
  have hi := fun he : badInfinity f=>no_event hf (.inr (.inl he))
  simp only [profile,Zeros.counts,Prod.mk.injEq] at hp
  have hrow : row f := ⟨hp.1,hp.2.1,by omega⟩
  obtain ⟨s,hs⟩ := ncard_eq_one.mp hp.2.1
  have hs' : s∈Zeros.saddles f := by rw [hs];rfl
  obtain ⟨z,hz⟩ := ncard_eq_one.mp hp.2.2.2
  have hu := (occupied_focus (occupied_iff.mpr (hc.trans_ne one_ne_zero))).2
  have hv : 0<det f 0 := by linarith only [hu,sq_nonneg (tr f 0)]
  refine ⟨s,⟨hi,hrow.degree hf,hp.1,hd,hh⟩,hf,hrow.full hf,hs'.1,hs'.2,?_,ht,hv,hr,?_,hc⟩
  · intro v hv hk
    exact mem_singleton_iff.mp (hs ▸ (show v∈Zeros.saddles f from ⟨hv,hk⟩))
  intro x y _ _ hx hy hx' hy' tx ty
  have h₁ : x∈Zeros.sinks f := ⟨hx,hx',tx.lt_of_ne (trace_ne_zero hf x hx hx')⟩
  have h₂ : y∈Zeros.sinks f := ⟨hy,hy',ty.lt_of_ne (trace_ne_zero hf y hy hy')⟩
  rw [hz,mem_singleton_iff] at h₁ h₂
  exact h₁.trans h₂.symm

structure Expedition (a b : ℝ) (f : Coeff) (s : Plane) : Prop extends Venture a b f s where
  profile_eq : profile f=(1,1,2,1)

namespace Expedition
variable (h : Expedition a b f s)
include h
theorem near : ∀ᶠ g in 𝓝 f,vel g 0=0 → Factored g a b → ∃s,Expedition a b g s := by
  have hc := (continuous_id.prodMk continuous_const : Continuous (fun g : Coeff => (g,(0:Plane)))).tendsto f
  filter_upwards [h.rotor.near,Duet.Hyper.near_join h.regular,
    hc.eventually (Zeros.tr_continuous.continuousAt.eventually_const_lt h.source),
    hc.eventually (Capture.mark_constant h.regular h.rotor.base)] with g hr hj ht hk hz he
  have hp := (Chambers.profile_eq (mk_eq_of_joined hj.joined_subtype)).symm.trans h.profile_eq
  obtain ⟨v,hv⟩ := venture_of hj.target_mem hp h.pos he (hr hz) ht ((congrArg Prod.snd (hk hz)).trans h.one)
  exact ⟨v,hv,hp⟩
end Expedition

def stranded (a : ℝ) (f : Coeff) := ∃s,vel f s=0 ∧ det f s<0 ∧ depth a f s<0

theorem TurnBase.stranded (h : TurnBase f a b) (hf : stranded a f) : ∀ᶠ g in 𝓝 f,Crowd.stranded a g := by
  obtain ⟨s,hs,hd,hk⟩ := hf
  obtain ⟨w,hw⟩ := Zeros.branch_exists hs hd.ne
  have hh := (continuousAt_id.prodMk hw.continuous).tendsto
  rw [hw.start] at hh
  have he : ContinuousAt (fun g=>depth a g (w g)) f := by
    have hf : ContinuousAt (fun g=>frame a g) f := by
      have hv : ContinuousAt (fun g=>imageAt a g (1,0)-startAt a g) f :=
        (h.continuous_position _).sub h.continuous_offset
      have hz : ContinuousAt (fun g=>imageAt a g (0,1)-startAt a g) f :=
        (h.continuous_position _).sub h.continuous_offset
      simpa [imageAt,act] using hv.prodMk hz
    have hv : Continuous (fun p : Matrix2 × Plane=> act p.1 p.2) := by unfold act;fun_prop
    exact ((hv.continuousAt.comp (hf.prodMk hw.continuous)).add h.continuous_offset).snd
  have hv : depth a f (w f)<0 := by rwa [hw.start]
  filter_upwards [hw.solves,hh.eventually (Zeros.det_continuous.continuousAt.eventually_lt_const hd),
    he.eventually_lt_const hv] with g hg hd hv
  exact ⟨w g,hg,hd,hv⟩
end Chambers.Fence.Crowd
