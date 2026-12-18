import Node261

/-!
# One source node and three saddles

For negative leading class the Jacobian determinant is strictly
concave on every affine line. At the midpoint of two distinct zeros
the derivative kills their difference. If one determinant is positive,
the other must therefore be negative. This argument permits a direct
path from any source node matrix to the identity.
-/
open Set
noncomputable section
namespace Chambers.Node
open Chambers.Affine

/-- Add an arbitrary linear term to a given homogeneous pair. -/
def addLinear (A : Matrix2) (f : Coeff) : Coeff :=
  ![0,A.1.1,A.2.1,f 3,f 4,f 5,0,A.1.2,A.2.2,f 9,f 10,f 11]

theorem addLinear_vel (A : Matrix2) (f : Coeff) (p : Plane) :
    vel (addLinear A f) p = act A p + hom f p 0 := by
  ext <;> simp [vel,hom,addLinear,act] <;> ring

theorem addLinear_jac (A : Matrix2) (f : Coeff) : jac (addLinear A f) 0 = A := by
  ext <;> simp [jac,addLinear]

theorem addLinear_origin (A : Matrix2) (f : Coeff) : vel (addLinear A f) 0 = 0 := by
  rw [addLinear_vel,act_zero,zero_add]; simp [hom]

theorem addLinear_leading (A : Matrix2) (f : Coeff) :
    leadingTag (addLinear A f) = leadingTag f := by simp [leadingTag,addLinear]

theorem addLinear_delta (A : Matrix2) (f : Coeff) :
    delta (addLinear A f) = delta f := by simp [delta,addLinear]

theorem addLinear_self {f : Coeff} (h : vel f 0 = 0) : addLinear (jac f 0) f = f := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp [vel,hom] at h₁ h₂
  funext i
  fin_cases i <;> simp [addLinear,jac,h₁,h₂]

theorem addLinear_cont {X : Type*} [TopologicalSpace X] {A : X → Matrix2} {f : X → Coeff}
    (hA : Continuous A) (hf : Continuous f) :
    Continuous (fun t => addLinear (A t) (f t)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [addLinear] <;> fun_prop

theorem Nodal.id : Nodal Id2 := by norm_num [Nodal,Id2,trace,determinant,wedge]

def mix (A : Matrix2) (t : ℝ) := t • A + (1-t) • Id2

theorem Nodal.mix {A : Matrix2} (h : Nodal A) {t : ℝ} (ht : t ∈ Icc 0 1) :
    Nodal (mix A t) := by
  rcases eq_or_lt_of_le ht.1 with he|he
  · simpa [Node.mix,←he] using Nodal.id
  have hd : determinant (Node.mix A t) =
      t^2*determinant A + t*(1-t)*trace A + (1-t)^2 := by
    simp [Node.mix,determinant,trace,wedge,Id2]; ring
  have he' : trace (Node.mix A t) = t*trace A + 2*(1-t) := by
    simp [Node.mix,trace,Id2]; ring
  rw [Nodal,hd,he']
  have hs : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  refine ⟨?_,?_,?_⟩
  · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (mul_pos (sq_pos_of_pos he) h.1) (mul_nonneg (mul_nonneg he.le hs) h.2.1.le))
      (sq_nonneg _)
  · exact add_pos_of_pos_of_nonneg (mul_pos he h.2.1) (by positivity)
  · nlinarith only [mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg t)]

private theorem midpoint (f : Coeff) (p v : Plane) :
    det f (p+v) + det f (p-v) = 2*det f p + 2*determinant (SaddleForm.matrix f v 0) := by
  simp [det,determinant,wedge,SaddleForm.matrix]
  ring

theorem opposite_sign_of_negative {f : Coeff} (hl : leadingTag f = -2)
    {p q : Plane} (hp : vel f p = 0) (hq : vel f q = 0) (hne : q ≠ p) :
    det f p + det f q < 0 := by
  let m := (1/2:ℝ) • (p+q)
  let v := (1/2:ℝ) • (p-q)
  have hu : m+v = p := by ext <;> simp [m,v] <;> ring
  have hw : m-v = q := by ext <;> simp [m,v] <;> ring
  have hv : v ≠ 0 := smul_ne_zero (by norm_num) (sub_ne_zero.mpr hne.symm)
  have hz : act (jac f m) v = 0 := by simp only [central,hu,hw,hp,hq,sub_self,smul_zero]
  have hd : det f m = 0 := by
    rw [←determinant_jac]
    by_contra h
    exact SaddleForm.nonzero_act h hv hz
  rw [←hu,←hw,midpoint,hd]
  exact (by linarith only [(SaddleForm.neg_iff f).mp hl v hv])

theorem three_point {f : Coeff} (hl : leadingTag f = -2)
    {p : Plane} (hp : vel f p = 0) (hA : Nodal (jac f p)) : At f p := by
  rw [Nodal,determinant_jac,trace_jac] at hA
  refine ⟨hp,hA.1,hA.2.1,hA.2.2,?_⟩
  intro q hq he
  linarith only [opposite_sign_of_negative hl hp hq he,hA.1]

theorem three_family {f : Coeff} (hl : leadingTag f = -2) {A : Matrix2} (hA : Nodal A) :
    addLinear A f ∈ Locus (-2) 3 := by
  have hn := (addLinear_leading A f).trans hl
  refine ⟨SaddleForm.infinity_good hn,hn,ite_eq_left (negative_delta_pos _ hn),0,?_⟩
  exact three_point hn (addLinear_origin A f) (by rwa [addLinear_jac])

private def toPair (f : Coeff) : Coeff :=
  ![1,0,0,f 3,f 4,f 5,0,0,0,f 9,f 10,f 11]

/-- Every negative leading pair occurs in the two-saddle family. -/
private theorem same_leading {f : Coeff} (h : leadingTag f = -2) :
    ∃ g ∈ SaddleForm.domain, addLinear Id2 g = addLinear Id2 f := by
  refine ⟨toPair f,⟨?_,by simpa [toPair,leadingTag] using h⟩,by simp [toPair,addLinear]⟩
  intro p hp
  have hn : p ≠ 0 := by rintro rfl; simp [vel,hom,toPair] at hp
  have he : det (toPair f) p = determinant (SaddleForm.matrix f p 0) := by
    simp [det,toPair,determinant,wedge,SaddleForm.matrix]; ring
  rw [he]
  exact (SaddleForm.neg_iff f).mp h p hn

def baseThree := addLinear Id2 SaddleForm.base

theorem joined_three {f : Coeff} (h : f ∈ Locus (-2) 3) :
    JoinedIn (Locus (-2) 3) baseThree f := by
  obtain ⟨g,hg,hj⟩ := join_origin h
  have hl : leadingTag g = -2 := hj.target_mem.2.1
  obtain ⟨w,hw,he⟩ := same_leading hl
  have hc : Continuous (addLinear Id2) := addLinear_cont continuous_const continuous_id
  have sub : addLinear Id2 '' SaddleForm.domain ⊆ Locus (-2) 3 := by
    rintro _ ⟨x,hx,rfl⟩
    exact three_family hx.2 Nodal.id
  have h₁ := ((SaddleForm.joined hw).map hc.continuousOn).mono sub
  rw [he] at h₁
  have h₂ : JoinedIn (Locus (-2) 3) (addLinear Id2 g) g := by
    let F := fun t : ℝ => addLinear (mix (jac g 0) t) g
    have hF : Continuous F := addLinear_cont (by unfold mix; fun_prop) continuous_const
    apply JoinedIn.ofLine hF.continuousOn (by simp [F,mix]) (by simp [F,mix,addLinear_self hg.1])
    rintro _ ⟨t,ht,rfl⟩
    exact three_family hl (hg.nodal.mix ht)
  exact (h₁.trans h₂).trans hj.symm

theorem three_saddles : IsPathConnected (Locus (-2) 3) :=
  ⟨baseThree,three_family SaddleForm.base_mem.2 Nodal.id,fun _ hf => joined_three hf⟩

end Chambers.Node
