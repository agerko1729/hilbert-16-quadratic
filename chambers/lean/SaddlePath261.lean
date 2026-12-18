import SaddleForm261
import AffinePath261

/-!
# Connectedness of the two-saddle family

For each field follow a path of right actions to place its saddles.
Contract the residual four parameters in two stages. Finally deform
the negative-determinant target basis to a fixed reflection. No
choice of a continuously ordered pair of saddles in the full
coefficient space is needed.
-/
open Set Function
noncomputable section
namespace Chambers.SaddleForm
open Chambers.Affine

theorem right_cont {X : Type*} [TopologicalSpace X]
    {F : X → Coeff} {M : X → Matrix2} {u : X → Plane}
    (hF : Continuous F) (hM : Continuous M) (hu : Continuous u) :
    Continuous (fun x => rightPair (F x) (M x) (u x)) := by
  apply continuous_recover
  intro z
  have he : Continuous (fun x => extFrame (M x) (u x) z) := by
    simp only [ext_apply,act]
    fun_prop
  unfold Function.comp pairH hom
  fun_prop

theorem left_cont {X : Type*} [TopologicalSpace X]
    {F : X → Coeff} {M : X → Matrix2} (hF : Continuous F) (hM : Continuous M) :
    Continuous (fun x => leftPair (F x) (M x)) := by
  apply continuous_recover
  intro z
  unfold Function.comp pairH hom act
  fun_prop

theorem standard_cont {X : Type*} [TopologicalSpace X]
    {c d h k : X → ℝ} (hc : Continuous c) (hd : Continuous d)
    (hh : Continuous h) (hk : Continuous k) :
    Continuous (fun x => standard (c x) (d x) (h x) (k x)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [standard] <;> fun_prop

theorem right_identity (f : Coeff) : rightPair f Id2 0 = f := by
  apply pair_inj
  funext z
  simp only [rightPair_spec,ext_apply,act_id,smul_zero,add_zero]

theorem join_right {f : Coeff} (hf : f ∈ domain) {N : Matrix2}
    (hN : 0 < determinant N) (u : Plane) : JoinedIn domain f (rightPair f N u) := by
  have hu : JoinedIn (univ : Set Plane) 0 u := by
    let L : ℝ → Plane := fun t => t • u
    have hl : Continuous L := by unfold L; fun_prop
    exact JoinedIn.ofLine hl.continuousOn (by simp [L]) (by simp [L]) (subset_univ _)
  let S := directMatrices ×ˢ (univ : Set Plane)
  let F : Matrix2 × Plane → Coeff := fun v => rightPair f v.1 v.2
  have hF : Continuous F := right_cont continuous_const continuous_fst continuous_snd
  have hs : F '' S ⊆ domain := by
    rintro _ ⟨p,hp,rfl⟩
    exact right_closed hf hp.1 p.2
  have hh := (((join_matrix hN).prod hu).map hF.continuousOn).mono hs
  simpa only [F,right_identity] using hh

/-- Contract the linear terms without changing the inequality on the
quadratic part or allowing an extra root on the second factor line. -/
theorem Good.linear {c d h k t : ℝ} (hg : Good c d h k) (ht : t ∈ Icc 0 1) :
    Good c (t*d) h (t*k) := by
  have hu : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  have hv : (t*k)^2 ≤ k^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg k)]
  refine ⟨hg.1,lt_of_le_of_lt hv hg.2.1,?_⟩
  calc
    (t*d+2*h*(t*k))^2 = t^2*(d+2*h*k)^2 := by ring
    _ ≤ (d+2*h*k)^2 := by simpa using mul_le_mul_of_nonneg_right hu (sq_nonneg (d+2*h*k))
    _ < 4*(-c-h^2)*(1-k^2) := hg.2.2
    _ ≤ 4*(-c-h^2)*(1-(t*k)^2) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hv 1) (by linarith only [hg.1])

private theorem good_leading {c h t : ℝ} (hc : c+h^2 < 0) (ht : t ∈ Icc 0 1) :
    Good (t*c - (1-t)) 0 (t*h) 0 := by
  have hu : t^2 ≤ t := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hv : (t*h)^2 ≤ t*h^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg h)]
  have hh : t*c - (1-t) + (t*h)^2 < 0 := by
    rcases eq_or_lt_of_le ht.1 with he|he
    · simp [←he]
    · nlinarith only [mul_neg_of_pos_of_neg he hc,hv,ht.2]
  exact ⟨hh,by norm_num,by nlinarith only [hh]⟩

theorem good_base : Good (-1) 0 0 0 := by norm_num [Good]

theorem join_parameters {c d h k : ℝ} (hg : Good c d h k) {M : Matrix2}
    (hM : determinant M < 0) : JoinedIn domain (leftPair (standard (-1) 0 0 0) M)
      (leftPair (standard c d h k) M) := by
  have ha : JoinedIn domain (leftPair (standard (-1) 0 0 0) M)
      (leftPair (standard c 0 h 0) M) := by
    let F := fun t : ℝ => leftPair (standard (t*c-(1-t)) 0 (t*h) 0) M
    have hF : Continuous F := by
      apply left_cont _ continuous_const
      apply standard_cont <;> fun_prop
    apply JoinedIn.ofLine hF.continuousOn (by simp [F]) (by simp [F])
    rintro _ ⟨t,ht,rfl⟩
    exact realize (good_leading hg.1 ht) hM
  apply ha.trans
  let T := fun t : ℝ => leftPair (standard c (t*d) h (t*k)) M
  have hT : Continuous T := by
    apply left_cont _ continuous_const
    apply standard_cont <;> fun_prop
  apply JoinedIn.ofLine hT.continuousOn (by simp [T]) (by simp [T])
  rintro _ ⟨t,ht,rfl⟩
  exact realize (hg.linear ht) hM

private def flip (M : Matrix2) := (M.1,-M.2)

private theorem flip_det (M : Matrix2) : determinant (flip M) = -determinant M := by
  simp [flip,determinant,wedge]
  ring

def reflectedId : Matrix2 := ((1,0),(0,-1))
def base : Coeff := leftPair (standard (-1) 0 0 0) reflectedId

theorem base_mem : base ∈ domain :=
  realize good_base (by norm_num [reflectedId,determinant,wedge])

theorem join_target {M : Matrix2} (hm : determinant M < 0) :
    JoinedIn domain base (leftPair (standard (-1) 0 0 0) M) := by
  let F := fun m : Matrix2 => leftPair (standard (-1) 0 0 0) (flip m)
  have hF : Continuous F := left_cont continuous_const (by unfold flip; fun_prop)
  have H : 0 < determinant (flip M) := by rw [flip_det]; exact neg_pos.mpr hm
  have hi : F '' directMatrices ⊆ domain := by
    rintro _ ⟨m,h,rfl⟩
    exact realize good_base (by rw [flip_det]; exact neg_neg_of_pos h)
  have hh := ((join_matrix H).map hF.continuousOn).mono hi
  simpa [F,base,flip,reflectedId,Id2] using hh

theorem joined {f : Coeff} (hf : f ∈ domain) : JoinedIn domain base f := by
  obtain ⟨N,u,M,c,d,h,k,hN,hM,ha,hb,hc,he⟩ := normal_form (infinity_good hf.2) hf.1 hf.2
  have h₁ := join_right hf hN u
  rw [he] at h₁
  have hg : Good c d h k := ⟨ha,hb,hc⟩
  exact ((join_target hM).trans (join_parameters hg hM)).trans h₁.symm

theorem connected : IsPathConnected domain := ⟨base,base_mem,fun _ hf => joined hf⟩

end Chambers.SaddleForm
