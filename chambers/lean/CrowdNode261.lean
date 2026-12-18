import CrowdRoots261

/-! The innermost positive station is a strict sink node.
A linear arithmetic-mean estimate at the angular wall
is enough for both strict inequalities. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chart (pt)
variable {w : Binest.Data} {t : ℝ}

theorem mean_test {q a b v t : ℝ} (hl : 0<q) (hu : q<1) (ha : a∈Ioo 0 1) (hb : b∈Ioo 0 1) (hv : 0<v)
    (ht : t^2<4*(1-q)*q*a*b*v) :
    t < 1+q-q*(a+b-v) ∧ 4*q*(1-a)*(1-b)*(1+v)<(1+q-q*(a+b-v)-t)^2 := by
  let m := (a+b)/2
  have hm : 0<m := by unfold m;linarith only [ha.1,hb.1]
  have hr : 0<1-m := by unfold m;linarith only [ha.2,hb.2]
  have hq := sub_pos.mpr hu
  have hk : t^2<(m*((1-q)+q*v))^2 := by
    have h := mul_nonneg (show 0≤(1-q)*q*v by positivity) (sq_nonneg (a-b))
    have h' := mul_nonneg (sq_nonneg m) (sq_nonneg ((1-q)-q*v))
    unfold m at h' ⊢
    linarith only [ht,h,h']
  have ht' : t<m*((1-q)+q*v) := by
    by_contra! he
    exact hk.not_ge (pow_le_pow_left₀ (by positivity) he 2)
  have h₁ : 0<(1-m)*(1+q+q*v) := by positivity
  have h₂ : (1-m)*(1+q+q*v)<1+q-q*(a+b-v)-t := by unfold m at ht' ⊢;linarith only [ht']
  refine ⟨sub_pos.mp (h₁.trans h₂),lt_of_le_of_lt ?_ (pow_lt_pow_left₀ h₂ h₁.le (by decide : 2≠0))⟩
  have h := mul_nonneg (show 0≤q*(1+v) by positivity) (sq_nonneg (a-b))
  have h' := mul_nonneg (sq_nonneg (1-m)) (sq_nonneg (1-q-q*v))
  unfold m at h' ⊢
  linarith only [h,h']

theorem Roots.node (h : Roots w) (hg : Oval (w.chart t)) :
    tr (w.F t) w.y<0 ∧ 4*det (w.F t) w.y<(tr (w.F t) w.y)^2 := by
  let k := -w.Y
  have hk : 0<k := neg_pos.mpr h.Y
  have hn : k≠0 := hk.ne'
  have hy : w.Y= -k := by simp [k]
  have ha : w.A/k∈Ioo 0 1 := ⟨div_pos h.A hk,(div_lt_one hk).mpr (h.ax.trans h.xy)⟩
  have hb : w.X/k∈Ioo 0 1 := ⟨div_pos h.X hk,(div_lt_one hk).mpr h.xy⟩
  have ht : (t/k^2)^2<4*(1-w.q)*w.q*(w.A/k)*(w.X/k)*(w.B/k) := by
    have hv := hg.gap
    change t^2+4*(1-w.q)*(w.q*w.A*w.X*w.B*w.Y)<0 at hv
    rw [hy] at hv
    apply lt_of_mul_lt_mul_right _ (show 0≤k^4 by positivity)
    field_simp
    linarith only [hv]
  obtain ⟨h₁,h₂⟩ := mean_test h.lo h.hi ha hb (div_pos h.B hk) ht
  let a := 1+w.q-w.q*(w.A/k+w.X/k-w.B/k)-t/k^2
  have he : tr (w.F t) w.y= -k*a := by
    simp [w.form,Chart.rect,Binest.Data.y,pt,tr,Binest.Data.D,a,hy]
    field_simp;ring
  have hf : det (w.F t) w.y=k^2*(w.q*(1-w.A/k)*(1-w.X/k)*(1+w.B/k)) := by
    rw [w.detY h.Y.ne,hy]
    field_simp;ring
  rw [he,hf]
  refine ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos hk) (sub_pos.mpr h₁),?_⟩
  change _<a^2 at h₂
  linarith only [mul_lt_mul_of_pos_left h₂ (sq_pos_of_ne_zero hn)]
end Chambers.Fence.Crowd
