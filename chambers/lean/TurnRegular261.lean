import WheelCompare261
import TurnNode261

/-!
# Regularity of focus-to-node paths

A common affine frame centers the focus and fixes its rotation
sign. The comparison therefore applies to both senses of rotation.
-/
open Set
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {M : Matrix2} {f g : Coeff} {u p : Plane}

theorem NoOrbit.push (h : NoOrbit f) (hm : Pushes M u f g) : NoOrbit g := by
  intro z T hz
  let R := hm.inverse.orbital
  exact h _ _ (R.orbit hz (R.speed hz.toTrajectory))

theorem NoOrbit.neg (h : NoOrbit f) : NoOrbit (-f) := by
  intro z T hz
  have hr := hz.reverse
  rw [neg_one_smul,neg_neg] at hr
  exact h _ _ hr

def standard (f : Coeff) (p : Plane) : Matrix2 := ((1,0),(0,(jac f p).1.2))
theorem determinant_standard (f : Coeff) (p : Plane) : determinant (standard f p) = (jac f p).1.2 := by
  simp [standard,determinant,wedge]

theorem rotor_push (hf : vel f p = 0) (hs : Node.Focus (jac f p))
    (hm : Pushes M u f g) (he : act M p+u = 0) (hd : 0 < determinant M*(jac f p).1.2) :
    Rotor g := by
  refine ⟨by rw [←he,hm.forward,hf,act_zero,he],?_⟩
  intro v hv
  let w := act (inv M) v
  have hw : act M w = v := act_inv M v hm.nonsingular
  have hn : w ≠ 0 := hm.inverse.act_ne hv
  have hq := hs.sign hn
  have hh := Node.Pair.Patch.sign_cross (by rwa [mul_comm] : 0 < (jac f p).1.2*determinant M) hq
  rw [initial,←he,←hw,←act_comp (jac g (act M p+u)) M w,hm.derivative,act_comp,act_wedge]
  exact hh

theorem surj_frame (hm : Pushes M u f g) (q : Plane) : ∃ s, q = act M s+u :=
  ⟨act (inv M) (q-u),by rw [act_inv _ _ hm.nonsingular,sub_add_cancel]⟩

theorem frame_zeros (hm : Pushes M u f g) (q : Plane) :
    act M q+u ∈ zeros g ↔ q ∈ zeros f := by
  change vel g (act M q + u) = 0 ↔ vel f q = 0
  rw [hm.forward]
  exact ⟨fun he => not_ne_iff.mp fun hn => hm.act_ne hn he,fun he => by rw [he,act_zero]⟩

theorem source_push (h : Node.Source f p) (hm : Pushes M u f g) :
    Node.Source g (act M p+u) := by
  unfold Node.Source
  rw [hm.forward,h.1,act_zero,(hm.eigenvalues p).1,(hm.eigenvalues p).2]
  refine ⟨rfl,h.2.1,h.2.2.1,?_⟩
  intro q hq hn
  obtain ⟨r,rfl⟩ := surj_frame hm q
  rw [(hm.eigenvalues _).2]
  exact h.2.2.2 _ ((frame_zeros hm r).mp hq) fun he => hn (by rw [he])

theorem signed_turn (hf : f ∈ U) (hn : NoOrbit f) (hs : Node.Source f p)
    (hfocus : Node.Focus (jac f p)) (hg : g ∈ Node.turnRegion f p)
    (hgfocus : Node.Focus (jac g p)) : g ∈ U ∧ NoOrbit g := by
  obtain ⟨hi,hsg,he,_,_,hsign,hin⟩ := hg
  let M := standard f p
  let u := -act M p
  have hd : determinant M = (jac f p).1.2 := determinant_standard _ _
  have h₀ : 0 < determinant M*(jac g p).1.2 := by rw [hd]; exact hsign hgfocus
  have hM := left_ne_zero_of_mul h₀.ne'
  have h₁ : 0 < determinant M*(jac f p).1.2 := by rw [←hd]; exact mul_self_pos.mpr hM
  let F := change M u f
  let G := change M u g
  have hF : Pushes M u f F := change_spec _ _ _ hM
  have hG : Pushes M u g G := change_spec _ _ _ hM
  have he' : zeros G = zeros F := by
    ext q
    obtain ⟨v,rfl⟩ := surj_frame hF q
    rw [frame_zeros hG,frame_zeros hF,he]
  have hp : act M p+u = 0 := add_neg_cancel _
  have hw : Inward F G := by
    intro q
    obtain ⟨v,rfl⟩ := surj_frame hF q
    rw [hG.forward,hF.forward,act_wedge,hd]
    exact hin v
  obtain ⟨hu,ho⟩ := turn (hF.regular.mpr hf) (hn.push hF) (fun he => hi (hG.inverse.infinity he))
    (hp ▸ source_push hs hF) (hp ▸ source_push hsg hG)
    (rotor_push hs.1 hfocus hF hp h₁) (rotor_push hsg.1 hgfocus hG hp h₀) he' hw
  exact ⟨hG.regular.mp hu,ho.push hG.inverse⟩

end Chambers.Wheel

namespace Chambers.Node
open Chambers.Wheel Chambers.Affine
variable {f : Coeff} {p : Plane}

theorem source_reach (h : Source f p) (hf : f ∈ U) (hn : NoOrbit f) :
    ∃ g ∈ algebraic, JoinedIn U f g :=
  source_reach_of_regular_turn h hf fun hfocus _ hg hgfocus =>
    (signed_turn hf hn h hfocus hg hgfocus).1

theorem reach (hf : f ∈ U) (hp : (config f).1 = 1) (hn : NoOrbit f) :
    ∃ g ∈ algebraic, JoinedIn U f g := by
  rcases find_one hf hp with ⟨p,hp⟩|⟨p,hp⟩
  · exact source_reach hp hf hn
  obtain ⟨g,hg,hj⟩ := source_reach hp ((neg_U _).mpr hf) hn.neg
  have hi : (fun v : Coeff => -v) '' U ⊆ U := by
    rintro _ ⟨v,hv,rfl⟩; exact (neg_U _).mpr hv
  exact ⟨-g,neg_algebraic hg,by simpa using (hj.map continuous_neg.continuousOn).mono hi⟩

end Chambers.Node
