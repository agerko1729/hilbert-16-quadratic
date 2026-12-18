import DuplexLow261
import OvalMotion261

/-! An explicit path for two signed sources in the
two-equilibrium low-index tube. -/
open Set
noncomputable section
namespace Chambers.Fence.Two
open Chambers.Fence.Fact Chambers.Fence.Fact.Shape
variable {u v : Shape} {b c t : ℝ}

def bar (u : Shape) := max u.start u.stop
def J (u : Shape) := 4*(1-u.q)*u.q*u.D
def step (u : Shape) (b : ℝ) := max (u.s^2/4) (b^2/J u)

structure Active (u : Shape) (b : ℝ) : Prop extends u.Base where
  fits : b^2<u.width
  top : u.start<b
  bot : u.stop<b

theorem Active.ends (h : Active u b) : Ends (u.curve b) M u.N := h.toBase.ends h.fits
theorem Active.tm (h : Active u b) : 0<tr (u.F b) M := by
  rw [F,Shape.tm];exact sub_pos.mpr h.top
theorem Active.tn (h : Active u b) : tr (u.F b) u.N<0 := by
  rw [F,Shape.tn _ _ h.right.ne'];exact div_neg_of_neg_of_pos (sub_neg.mpr h.bot) h.right
theorem Active.clear (h : Active u b) : 0<b := by
  have hp := mul_lt_mul_of_pos_left h.top h.right
  have hq := h.bot
  unfold start stop at *
  have hd : 0<b*(1+u.D) := by
    linarith only [hp,hq,mul_pos (mul_pos h.right (show 0<1+2*u.q by linarith only [h.lo]))
      (add_pos zero_lt_one h.right)]
  exact pos_of_mul_pos_left hd (add_pos zero_lt_one h.right).le
theorem Active.low (h : Active u b) (hl : u.q≤1/3) : u.F b∈U :=
  h.ends.low_dual h.clear h.tm h.tn hl
theorem J_pos (h₁ : 0<u.q) (h₂ : u.q<1) (h₃ : 0<u.D) : 0<J u := by unfold J;positivity
theorem slab (h₁ : 0<u.q) (h₂ : u.q<1) (h₃ : 0<u.D) :
    Active u b ↔ bar u<b ∧ step u b<u.P := by
  have hp := J_pos h₁ h₂ h₃
  simp only [bar,step,max_lt_iff,div_lt_iff₀ (by norm_num : (0:ℝ)<4),div_lt_iff₀ hp]
  rw [mul_comm u.P,show u.P*J u=u.width by rw [mul_comm];rfl]
  exact ⟨fun h => ⟨⟨h.top,h.bot⟩,h.gap,h.fits⟩,fun h => ⟨⟨h₁,h₂,h₃,h.2.1⟩,h.2.2,h.1.1,h.1.2⟩⟩

def mid (u v : Shape) (t : ℝ) : Shape := ⟨mix u.q v.q t,mix u.D v.D t,mix u.s v.s t,0⟩
def rate (u v : Shape) (b c t : ℝ) := bar (mid u v t)+mix (b-bar u) (c-bar v) t
def path (u v : Shape) (b c t : ℝ) : Shape := {mid u v t with
  P:=step (mid u v t) (rate u v b c t)+mix (u.P-step u b) (v.P-step v c) t}

theorem begin_at (u v : Shape) (b c : ℝ) : rate u v b c 0=b ∧ path u v b c 0=u := by
  simp [rate,path,mid,mix,bar,start,stop,d,step,J]
theorem end_at (u v : Shape) (b c : ℝ) : rate u v b c 1=c ∧ path u v b c 1=v := by
  simp [rate,path,mid,mix,bar,start,stop,d,step,J]
theorem mix_bound {p q a : ℝ} (hp : p<a) (hq : q<a) (ht : t∈Icc 0 1) : mix p q t < a := by
  have h := mix_pos (sub_pos.mpr hp) (sub_pos.mpr hq) ht
  unfold mix at *;linarith only [h]

theorem Active.route (h : Active u b) (h' : Active v c) (ht : t∈Icc 0 1) :
    Active (path u v b c t) (rate u v b c t) := by
  have ha := (slab h.lo h.hi h.right).mp h
  have hb := (slab h'.lo h'.hi h'.right).mp h'
  apply (slab (u:=path u v b c t) (mix_pos h.lo h'.lo ht) (mix_bound h.hi h'.hi ht)
    (mix_pos h.right h'.right ht)).mpr
  exact ⟨lt_add_of_pos_right _ (mix_pos (sub_pos.mpr ha.1) (sub_pos.mpr hb.1) ht),
    lt_add_of_pos_right _ (mix_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.2) ht)⟩

theorem Active.travel (h : Active u b) (h' : Active v c) (ht : t∈Icc 0 1) :
    ContinuousAt (fun t => (path u v b c t).F (rate u v b c t)) t := by
  have he := h.route h' ht
  have hp : J (mid u v t)≠0 := (J_pos he.lo he.hi he.right).ne'
  have hr : ContinuousAt (rate u v b c) t := by unfold rate bar start stop d mid mix;fun_prop
  have hw : ContinuousAt (fun y => J (mid u v y)) t := by unfold J mid mix;fun_prop
  have hmid : Motion (mid u v) t := by constructor <;> simp [mid,mix] <;> fun_prop
  have hs : ContinuousAt (fun y => step (mid u v y) (rate u v b c y)) t :=
    ((hmid.s.pow 2).div_const _).max ((hr.pow 2).div hw hp)
  have ha : Motion (path u v b c) t :=
    ⟨hmid.q,hmid.D,hmid.s,hs.add (by unfold mix;fun_prop)⟩
  exact ha.field hr

theorem Active.join (h : Active u b) (h' : Active v c) (hu : u.q≤1/3) (hv : v.q≤1/3) :
    JoinedIn U (u.F b) (v.F c) := by
  let g := fun t => (path u v b c t).F (rate u v b c t)
  have hg : ContinuousOn g (Icc 0 1) := fun _ ht => (h.travel h' ht).continuousWithinAt
  apply JoinedIn.ofLine hg (by simp only [g,(begin_at u v b c).1,(begin_at u v b c).2])
    (by simp only [g,(end_at u v b c).1,(end_at u v b c).2])
  rintro _ ⟨t,ht,rfl⟩
  apply (h.route h' ht).low
  change mix u.q v.q t≤1/3
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left hv ht.1]
end Chambers.Fence.Two
