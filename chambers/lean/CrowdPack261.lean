import CrowdRoots261

/-! Interpolate the quartic at three distinct nonzero roots.
Its constant and leading coefficients fix the fourth root. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Offset (Raw)
open Chart (pt quartic)
variable {p : Raw} {m n z : Plane} {w : Binest.Data} {t : ℝ}

theorem poly_three {a b c u v z : ℝ} (ha : a*u^2+b*u+c=0) (hb : a*v^2+b*v+c=0) (hc : a*z^2+b*z+c=0)
    (h : u≠v) (h' : u≠z) (h'' : v≠z) : a=0 ∧ b=0 ∧ c=0 := by
  have hu (r : ℝ) (hr : a*r^2+b*r+c=0) (hn : u≠r) : a*(u+r)+b=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hn)
    linear_combination ha-hr
  have h₁ := hu v hb h
  have h₂ := hu z hc h'
  have h₃ : a=0 := (mul_eq_zero.mp (show a*(v-z)=0 by linarith only [h₁,h₂])).resolve_right (sub_ne_zero.mpr h'')
  subst a
  simp only [zero_mul,zero_add] at h₁
  subst b;simp_all

theorem pack (h : Oval p) (hg : p.g=1) (hm : vel p.make m=0) (hn : vel p.make n=0) (hz : vel p.make z=0)
    (hm' : m.1<0) (hn' : 0<n.1) (hz' : z.1<0) (he : z.1≠m.1) :
    ∃w : Binest.Data,0<w.A ∧ 0<w.X ∧ 0<w.B ∧ w.Y<0 ∧ w.chart p.B=p := by
  let w : Binest.Data := ⟨p.q,-m.1,-z.1,n.1,p.C/(p.q*(-m.1)*(-z.1)*n.1)⟩
  have ha := mul_pos (mul_pos (mul_pos h.lo (neg_pos.mpr hm')) (neg_pos.mpr hz')) hn'
  have hc : w.C=p.C := mul_div_cancel₀ _ ha.ne'
  refine ⟨w,neg_pos.mpr hm',neg_pos.mpr hz',hn',div_neg_of_neg_of_pos h.cp ha,?_⟩
  have hr (u : Plane) (hu : vel p.make u=0) (hu' : quartic (w.F p.B) u.1=0) :
      (w.D-p.d)*u.1^2+(w.J+p.B-p.j)*u.1+(p.e-w.E)=0 := by
    obtain ⟨hn,he⟩ := (rectangular p).point hu h.offset.ne'
    have hv := ((rectangular p).root hn).mp (he ▸ hu)
    rw [w.form,Chart.rect_q,hc] at hu'
    rw [show p.make=Chart.rect p.j p.d p.e p.q p.B p.C p.g from rfl,Chart.rect_q,hg] at hv
    apply (mul_eq_zero.mp ?_).resolve_left hn
    rw [show w.q=p.q from rfl] at hu'
    linear_combination hu'-hv
  have hA := hr _ hm (by rw [w.poly];simp [w])
  have hB := hr _ hn (by rw [w.poly];simp [w])
  have hX := hr _ hz (by rw [w.poly];simp [w])
  obtain ⟨hd,hj,he⟩ := poly_three hA hB hX (hm'.trans hn').ne he.symm (hz'.trans hn').ne'
  unfold Binest.Data.chart
  rw [hc,sub_eq_zero.mp hd,sub_eq_zero.mp hj,←sub_eq_zero.mp he,←hg]

def perm (w : Binest.Data) (a b c : ℝ) : Binest.Data := ⟨w.q,a,b,w.B,-c⟩
theorem sorted (hq : 0<w.q) (hk : w.q<1) (ha : 0<w.A) (hx : 0<w.X) (hb : 0<w.B) (hy : w.Y<0)
    (hf : SimpleZeros (w.F t)) : ∃u, Roots u ∧ u.chart t=w.chart t := by
  obtain ⟨ha',_,hx',_⟩ := poles w ha.ne' hb.ne' hx.ne' hy.ne t
  have h₁ := hf _ ha'
  have h₂ := hf _ hx'
  rw [w.detL ha.ne'] at h₁
  rw [w.detX hx.ne'] at h₂
  have hAX : w.A≠w.X := by intro he; simp [he] at h₁
  have hAY : w.A≠ -w.Y := by intro he; simp [he] at h₁
  have hXY : w.X≠ -w.Y := by intro he; simp [he] at h₂
  have hr {a b c : ℝ} (ha : 0<a) (hab : a<b) (hbc : b<c) : Roots (perm w a b c) :=
    ⟨hq,hk,ha,hb,hab,by simpa [perm] using hbc⟩
  rcases lt_or_gt_of_ne hAX with hAX|hAX
  · rcases lt_or_gt_of_ne hXY with hXY|hXY
    · exact ⟨w,⟨hq,hk,ha,hb,hAX,hXY⟩,rfl⟩
    rcases lt_or_gt_of_ne hAY with hAY|hAY
    · refine ⟨_,hr ha hAY hXY,?_⟩
      simp only [Binest.Data.chart,Binest.Data.C,Binest.Data.D,Binest.Data.J,Binest.Data.E,perm];congr 1 <;> ring
    · refine ⟨_,hr (neg_pos.mpr hy) hAY hAX,?_⟩
      simp only [Binest.Data.chart,Binest.Data.C,Binest.Data.D,Binest.Data.J,Binest.Data.E,perm];congr 1 <;> ring
  · rcases lt_or_gt_of_ne hAY with hAY|hAY
    · refine ⟨_,hr hx hAX hAY,?_⟩
      simp only [Binest.Data.chart,Binest.Data.C,Binest.Data.D,Binest.Data.J,Binest.Data.E,perm];congr 1 <;> ring
    rcases lt_or_gt_of_ne hXY with hXY|hXY
    · refine ⟨_,hr hx hXY hAY,?_⟩
      simp only [Binest.Data.chart,Binest.Data.C,Binest.Data.D,Binest.Data.J,Binest.Data.E,perm];congr 1 <;> ring
    · refine ⟨_,hr (neg_pos.mpr hy) hXY hAX,?_⟩
      simp only [Binest.Data.chart,Binest.Data.C,Binest.Data.D,Binest.Data.J,Binest.Data.E,perm];congr 1 <;> ring
end Chambers.Fence.Crowd
