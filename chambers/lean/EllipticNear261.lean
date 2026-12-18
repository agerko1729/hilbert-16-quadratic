import EllipticStrong261
import NeutralDense261
import HyperNear261

/-! Persistence of the centered launch and avoidance of a
prescribed finite set of exceptional turn times. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Node
open Chambers.Affine Wheel
variable {f g : Coeff} {a b t : ℝ}

theorem Source.near (h : Source f 0) (hl : LeadingRegular f) :
    ∀ᶠ g in 𝓝 f, vel g 0=0 → Source g 0 := by
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections hl h.simple
  have hh : ∀ᶠ g in 𝓝 f, ∀ p ∈ zeros f, p ≠ 0 → det g (b p g)<0 := by
    apply (Zeros.finite hl h.simple).eventually_all.mpr
    intro p hp
    by_cases he : p=0
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    have hc := (continuousAt_id.prodMk (hb p hp).continuous).tendsto
    rw [(hb p hp).start] at hc
    exact (hc.eventually (Zeros.det_continuous.continuousAt.eventually_lt_const
      (h.2.2.2 p hp he))).mono fun _ h _ => h
  have ht := (continuous_id.prodMk continuous_const : Continuous (fun g : Coeff => (g,(0:Plane)))).tendsto f
  filter_upwards [hh,hbij,ht.eventually (hb 0 h.1).unique,
    ht.eventually (Zeros.det_continuous.continuousAt.eventually_const_lt h.2.1),
    ht.eventually (Zeros.tr_continuous.continuousAt.eventually_const_lt h.2.2.1)] with g hh hb he hd ht hg
  refine ⟨hg,hd,ht,?_⟩
  intro p hp hn
  obtain ⟨q,hq,rfl⟩ := hb.2.2 hp
  exact hh q hq (by rintro rfl;exact hn (he hg))

namespace Elliptic

theorem Launch.near (h : Launch a b f) : ∀ᶠ g in 𝓝 f,
    vel g 0=0 → Factored g a b → Launch a b g := by
  have hc : Continuous (fun g => (jac g 0).1.2) := by unfold jac;fun_prop
  have ht := (continuous_id.prodMk continuous_const : Continuous (fun g : Coeff => (g,(0:Plane)))).tendsto f
  filter_upwards [h.source.near (regular_of_mem h.regular),open_U.mem_nhds h.regular,
    ht.eventually (Capture.mark_constant h.regular h.rotor.base),
    hc.continuousAt.eventually_const_lt h.forward] with g hs hu hk hd hv hg
  have he : (sizes g 0).2=1 := (congrArg Prod.snd (hk hv)).trans h.one
  have hh : Focus (jac g 0) := by
    rw [Focus,trace_jac,determinant_jac]
    exact (occupied_focus (occupied_iff.mpr (he.trans_ne one_ne_zero))).2
  exact ⟨h.definite,hg,hu,hs hv,⟨hv,fun _ hp => pos_of_mul_pos_right (hh.sign hp) hd.le⟩,he⟩

theorem same_factor (hs : Unfold.same g f) (hh : Factored f a b) : Factored g a b := by
  obtain ⟨u,v,hh⟩ := hh
  exact ⟨u,v,fun p => by rw [show ang g p=ang f p by unfold ang;rw [hs]];exact hh p⟩

theorem same_left (hs : Unfold.same g f) (A : Matrix2) :
    Unfold.same (leftPair g A) (leftPair f A) :=
  fun p => by rw [SaddleForm.left_spec,SaddleForm.left_spec,hs]

theorem left_inv (A : Matrix2) (f : Coeff) (hd : determinant A≠0) :
    leftPair (leftPair f A) (inv A)=f ∧ leftPair (leftPair f (inv A)) A=f := by
  constructor <;> apply pair_inj <;> funext z <;> rw [leftPair_spec,leftPair_spec]
  · exact inv_act _ _ hd
  exact act_inv _ _ hd

def clears (a b : ℝ) (t : ℝ) (f : Coeff) := tr (F a b f t) 0 < 0 ∨ F a b f t ∈ U

theorem clears.near (h : clears a b t f) : ∀ᶠ g in 𝓝 f, clears a b t g := by
  have hc : Continuous (fun g => F a b g t) := SaddleForm.left_cont continuous_id continuous_const
  rcases h with h|h
  · have hd : Continuous (fun g => tr g 0) := by unfold tr;fun_prop
    exact ((hd.comp hc).continuousAt.eventually_lt_const h).mono fun _ h => .inl h
  exact ((hc.tendsto f).eventually (open_U.mem_nhds h)).mono fun _ h => .inr h

end Elliptic
end Chambers.Node
