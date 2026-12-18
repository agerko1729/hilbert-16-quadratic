import SctFace261

/-! Local horizontal coordinates and generic radial perturbations
    in the signed sector. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Chambers.Affine
open Node.Elliptic (key horizontal_tilt trans push_tilt)
open Wheel (tilt tilt_base tilt_cont)
variable {f g : Coeff} {A : Matrix2}

theorem Face.align (h : Face f) (hi : ¬badInfinity f) :
    ∃ (B : Coeff → Matrix2) (H : Coeff → Coeff), Tendsto H (𝓝 f) (𝓝 f) ∧
      ∀ᶠ k in 𝓝 f, 0<determinant (B k) ∧ Pushes (B k) 0 k (H k) ∧ Face (H k) := by
  have he : ang f (1,0)=0 := by simp [ang,hom,h.level]
  have hp : (1,0)≠(0:Plane) := by simp
  obtain ⟨r,h₀,hr,hs⟩ := root_branch' (fun hn => hi ⟨_,hp,he,.inr hn⟩) hp he
  let M := fun k => rotate (r k)
  let K := fun k => change (M k) 0 k
  have hd : 0<determinant (M f) := rotate_pos (h₀.trans_ne hp)
  have hM : ContinuousAt M f := by unfold M rotate;fun_prop
  have hK : ContinuousAt K f := change_contAt hM continuousAt_const continuousAt_id hd.ne'
  have hs' : K f=f := by
    rw [show K f=change (M f) 0 f from rfl,show M f=Id2 by simp [M,rotate,h₀,Id2],change_id]
  have hu : Tendsto K (𝓝 f) (𝓝 f) := by simpa only [hs'] using hK.tendsto
  refine ⟨M,K,hu,?_⟩
  filter_upwards [hs,hu.eventually h.near] with k hs ht
  exact ⟨rotate_pos hs.1,change_spec (M k) 0 k (rotate_pos hs.1).ne',ht (rotate_spec hs.1 hs.2)⟩

theorem Sector.align (h : Sector f) (hi : ¬badInfinity f) :
    ∃ (g : Coeff) (A : Matrix2) (B : Coeff → Matrix2) (H : Coeff → Coeff), 0<determinant A ∧
      Pushes A 0 f g ∧ Face g ∧ Tendsto H (𝓝 f) (𝓝 g) ∧
      ∀ᶠ k in 𝓝 f, 0<determinant (B k) ∧ Pushes (B k) 0 k (H k) ∧ Face (H k) := by
  obtain ⟨A,g,hA,hp,hg⟩ := h
  obtain ⟨B,H,he,hs⟩ := hg.align (fun h => hi (hp.inverse.infinity h))
  let K := change A 0
  have hc : Continuous K := change_cont continuous_const continuous_const continuous_id (fun _ => hA.ne')
  have ht : Tendsto K (𝓝 f) (𝓝 g) := (change_spec A 0 f hA.ne').unique hp ▸ hc.tendsto f
  refine ⟨g,A,fun k => compose (B (K k)) A,H ∘ K,hA,hp,hg,he.comp ht,?_⟩
  filter_upwards [ht.eventually hs] with k hs
  have he := (change_spec A 0 k hA.ne').comp hs.2.1
  simp only [act_zero,add_zero] at he
  exact ⟨by rw [det_comp];exact mul_pos hs.1 hA,he,hs.2.2⟩

theorem Sector.near (h : Sector f) (hi : ¬badInfinity f) : ∀ᶠ g in 𝓝 f, Sector g := by
  obtain ⟨g,A,B,H,_,_,_,_,hs⟩ := h.align hi
  exact hs.mono fun _ h => ⟨_,_,h⟩

theorem Sector.dense (h : Sector f) (hi : ¬badInfinity f) :
    ∃ᶠ v in 𝓝 (0:Plane), Generic (tilt f v) := by
  obtain ⟨A,g,hA,hp,hg⟩ := h
  have ht : Tendsto (tilt g) (𝓝 0) (𝓝 g) := by simpa only [tilt_base] using (tilt_cont g).tendsto 0
  have hv := (horizontal_tilt hg.level (fun h => hi (hp.inverse.infinity h))).and_eventually
    (ht.eventually hg.near)
  have hc : Continuous (Node.Elliptic.trans A) := by unfold Node.Elliptic.trans Wheel.slope;fun_prop
  have ht : Tendsto (Node.Elliptic.trans A) (𝓝 0) (𝓝 0) := by
    simpa only [show Node.Elliptic.trans A 0=0 by simp [Node.Elliptic.trans,Wheel.slope]] using hc.tendsto (0:Plane)
  apply ht.frequently
  exact hv.mono fun v hh => ⟨A,_,hA,push_tilt hp v,hh.2 (by simpa [Wheel.tilt] using hg.level),hh.1⟩

end Chambers.Sct
