import DuplexScale261

/-! The one-direction simple weak charts are exhaustive when
the companion is a source and the first Hopf quantity is negative. -/
open Set
noncomputable section
namespace Chambers.Twin.Branch
open Chambers.Affine
variable {a : Pair} {v k A h d V : ℝ}

theorem scale_parameters (ha : a.Good) :
    ∃ v k A h d V,0<v ∧ 0<k ∧ 1<A ∧ a=P v k A h d V := by
  have h₁ : 0<1-a.ρ := by nlinarith only [sq_nonneg (1-a.ρ),ha.2.2]
  have h₂ : 1-a.ρ<2 := by nlinarith only [sq_nonneg (1+a.ρ),ha.2.2]
  let A := 2/(1-a.ρ)
  have hA : 1<A := (lt_div_iff₀ h₁).2 (by simpa using h₂)
  have hn := zero_lt_one.trans hA
  let k := Real.sqrt (a.g/(a.v*A))
  have hk : 0<k := Real.sqrt_pos.2 (div_pos ha.1 (mul_pos ha.2.1 hn))
  have hv := ha.2.1
  have hg : a.g = a.v*k^2*A := by
    rw [show k^2=a.g/(a.v*A) from Real.sq_sqrt (le_of_lt (div_pos ha.1 (mul_pos hv hn)))]
    field_simp
  have hr : a.ρ=1-2/A := by unfold A;field_simp;ring
  refine ⟨a.v,k,A,a.μ*A/k,-a.β/(a.v*k),a.c/(a.v*k^2),hv,hk,hA,?_⟩
  unfold P
  have hh : k*(a.μ*A/k)/A=a.μ := by field_simp
  have hd : -a.v*k*(-a.β/(a.v*k))=a.β := by field_simp
  have hc : a.v*k^2*(a.c/(a.v*k^2))=a.c := by field_simp
  rw [hh,hd,hc,←hg,←hr]

theorem direction (hv : 0<v) (hk : 0<k) (hA : A≠0) :
    ∃ r : ℝ, r^3-d*r^2+(A+V)*r=h := by
  let f := F v k A h d V
  obtain ⟨⟨x,y⟩,hne,he⟩ := has_root f
  have hq : v*(x^3-k*d*x^2*y+k^2*(A+V)*x*y^2-k^3*h*y^3)=0 := by
    rw [←he]
    simp [ang,f,F,hom,Pair.form,P]
    field_simp;ring
  have hp := (mul_eq_zero.mp hq).resolve_left hv.ne'
  have hn : y≠0 := by
    intro h; subst y
    simp at hp
    exact hne (by simp [hp])
  refine ⟨x/(k*y),?_⟩
  field_simp
  linarith only [hp]

theorem pack (ha : a.RailData) (hb : a.β<0) (hi : angularTag (a.form (-a.β))=1)
    (hf : Hopf.first (a.form (-a.β)) (1,0)<0) :
    ∃ v k A m r u,0<v ∧ 0<k ∧ Range A m r u ∧
      a=P v k A (r*u) (2*m+r) (u-A+2*m*r) := by
  obtain ⟨v,k,A,h,d,V,hv,hk,hA,he⟩ := scale_parameters ha.good
  have hA₀ := zero_lt_one.trans hA
  obtain ⟨r,hr⟩ := direction (h:=h) (d:=d) (V:=V) hv hk hA₀.ne'
  let m := (d-r)/2
  let u := A+V-2*m*r
  have he' : a=P v k A (r*u) (2*m+r) (u-A+2*m*r) := by
    rw [he];congr 1 <;> simp only [u,m] <;> linarith only [hr]
  have hβ : -a.β=v*k*(2*m+r) := by rw [he'];simp [P]
  have hB := pos_of_mul_pos_right (hβ ▸ neg_pos.mpr hb) (mul_pos hv hk).le
  have hF : a.form (-a.β)=wall v k A m r u := by rw [hβ,he'];rfl
  have hs : sign A m r u < 0 := by
    rw [hF,wall,first hv hk hA₀.ne'] at hf
    exact neg_of_mul_neg_right hf (sq_nonneg _)
  have hd : delta (a.form (-a.β))<0 := by
    have hn := (a.delta_eq 0 (-a.β)).trans_ne ha.delta
    rcases lt_or_gt_of_ne hn with hn|hn
    · exact hn
    change (if 0<delta (a.form (-a.β)) then 3 else 1)=(1:ℕ) at hi
    rw [ite_eq_left hn] at hi;omega
  rw [hF,discriminant hA₀.ne'] at hd
  have hu : m^2<u := sub_neg.mp (neg_of_mul_neg_right (neg_of_mul_neg_left hd (sq_nonneg _)) (by positivity))
  have ht : 0≤u*r^2-2*A*m*r+A^2 := by
    nlinarith only [sq_nonneg (A-m*r),mul_nonneg (sub_nonneg.mpr hu.le) (sq_nonneg r)]
  have hp := mul_pos ha.cross (sq_pos_of_pos hA₀)
  rw [he',transverse hA₀.ne'] at hp
  have hu' := sub_pos.mp (pos_of_mul_pos_right (pos_of_mul_pos_left hp ht) (by positivity))
  exact ⟨v,k,A,m,r,u,hv,hk,⟨hA,hu',hu,hB,hs⟩,he'⟩
end Chambers.Twin.Branch