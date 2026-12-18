import CrowdLevel261
import CrowdSlab261

/-! Liénard velocity in reciprocal height. The restoring
term has just one zero above the saddle level. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine Wheel
variable {w : Binest.Data} {p : Plane} {t v : ℝ}
def C (w : Binest.Data) := w.F w.right
def J (w : Binest.Data) := {p : Plane | 1<w.X*p.2}
def freq (w : Binest.Data) := w.D+w.P*w.B
def R (w : Binest.Data) (v : ℝ) := w.q*(v-w.A)*(w.X-v)*(v+w.B)*(-w.Y-v)/v^2
def H (w : Binest.Data) (v : ℝ) := (v+w.B)*(freq w-w.P*v)/v
def raised (p : Plane) := p.1+p.2⁻¹
theorem motion (w : Binest.Data) (p : Plane) (hp : p.2≠0) :
    vel (C w) p=(w.q*(raised p)^2+(H w p.2⁻¹+p.2⁻¹)*raised p+R w p.2⁻¹,p.2*raised p) := by
  simp only [C,Binest.Data.form,right_form]
  ext <;> simp [vel,hom,Chart.rect,Binest.Data.J,Binest.Data.D,Binest.Data.P,Binest.Data.E,Binest.Data.C,
    R,H,freq,raised] <;> field_simp <;> ring
theorem target_height (w : Binest.Data) : w.a.2=w.A⁻¹ := by simp [Binest.Data.a,Chart.pt]
theorem saddle_height (w : Binest.Data) : w.x.2=w.X⁻¹ := by simp [Binest.Data.x,Chart.pt]
theorem initial_rate (w : Binest.Data) : (jac (C w) w.a).1.2=w.a.2 := by simp [C,jac,w.form,Chart.rect]
theorem corridor_open (w : Binest.Data) : IsOpen (J w) := isOpen_lt continuous_const (continuous_const.mul continuous_snd)

namespace Roots
variable (h : Roots w)
include h
theorem above : w.x.2<w.a.2 := by rw [target_height,saddle_height];exact (inv_lt_inv₀ h.X h.A).mpr h.ax
theorem belt : p∈J w ↔ w.x.2<p.2 := by rw [saddle_height,←one_div,div_lt_iff₀ h.X,mul_comm];rfl
theorem high (hp : p∈J w) : 0<p.2 := h.sides.2.2.1.trans (h.belt.mp hp)
theorem interval (hp : p∈J w) : p.2⁻¹∈Ioo 0 w.X :=
  ⟨inv_pos.mpr (h.high hp),by rw [←one_div,div_lt_iff₀ (h.high hp)];exact hp⟩
theorem slab_disk {K : Set Plane} (hc : Binest.Circle (w.F t) w.a K) : Binest.Disk w.a K⊆J w :=
  fun _ hp=>h.belt.mpr (higher_disk hc (h.poles t).2.2.1 h.sides.2.2.1.ne' h.above hp)
theorem restored (hv : v∈Ioo w.A w.X) : 0<R w v :=
  div_pos (mul_pos (mul_pos (mul_pos (mul_pos h.lo (sub_pos.mpr hv.1)) (sub_pos.mpr hv.2))
    (add_pos (h.A.trans hv.1) h.B)) (sub_pos.mpr (hv.2.trans h.xy))) (sq_pos_of_pos (h.A.trans hv.1))

theorem stop (hp : p∈J w) (hg : p.2<w.a.2) (he : (vel (C w) p).2=0) :
    0<wedge (p-w.a) (vel (C w) p) := by
  have hz := h.high hp
  have hq : w.A<p.2⁻¹ := by
    rw [target_height] at hg
    simpa only [inv_inv] using (inv_lt_inv₀ (inv_pos.mpr h.A) hz).mpr hg
  rw [motion w p hz.ne'] at he ⊢
  have hu := (mul_eq_zero.mp he).resolve_left hz.ne'
  simp only [wedge,Prod.snd_sub,hu,zero_pow (by decide : 2≠0),mul_zero,zero_add,zero_sub]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hg) (h.restored ⟨hq,(h.interval hp).2⟩))
end Roots

theorem positive_angular {s : Offset.Raw} (hs : Oval s) (hp : 0≤p.2) : 0≤ang s.make p := by
  rcases hp.eq_or_lt with he|he
  · simp [ang,hom,Offset.Raw.make,←he]
  have hh := ang_pos hs (t:=1) zero_lt_one (m:=(-p.1,p.2)) he
  have hv : ang (fast s 1) (-p.1,p.2)=ang s.make p := by simp [ang,hom,Offset.Raw.make,fast,reflect]
  exact hv ▸ hh.le

theorem Roots.test (h : Roots w) (ho : Oval (w.chart w.right)) (hf : Node.Focus (jac (C w) w.a))
    (hp : p∈J w) (hn : p≠w.a) (he : wedge (p-w.a) (vel (C w) p)≤0) :
    p.2<w.a.2 ∧ (vel (C w) p).2≠0 := by
  have ht : p.2<w.a.2 := by
    by_contra! hh
    have hi := positive_angular ho (p:=p-w.a) (sub_nonneg.mpr hh)
    have hv := hf.sign (sub_ne_zero.mpr hn)
    rw [initial_rate] at hv
    have hu := pos_of_mul_pos_right hv h.sides.1.le
    have hz : vel (C w) w.a=0 := (h.poles _).1
    have ha := Collar.expansion (C w) w.a (p-w.a)
    rw [hz,zero_add,add_sub_cancel] at ha
    rw [ha] at he
    change 0≤wedge (p-w.a) (hom (C w) (p-w.a) 0) at hi
    simp only [wedge,Prod.fst_add,Prod.snd_add] at hu he hi
    linarith only [hu,he,hi]
  exact ⟨ht,fun hh=>(h.stop hp ht hh).not_ge he⟩

end Chambers.Fence.Crowd
