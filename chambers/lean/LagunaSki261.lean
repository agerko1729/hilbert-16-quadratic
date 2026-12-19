import LagunaSkate261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar.Break.Vary
variable {a j σ:ℝ} {n:ℕ}
def path (a j:ℝ) (n:ℕ) (t:ℝ):=rail (a*t^n) (j/t) 0
def force (a:ℝ) (n:ℕ):=2*(a-1)/n
def trans (a:ℝ) (n:ℕ) (t:ℝ):=1+force a n*t
def cruise (a j:ℝ) (n:ℕ):=path a j n ∘ trans a n
def steer (a j:ℝ) (n:ℕ):=(a-2-force a n)*j
def lift (a:ℝ) (n:ℕ):=(n=4 ∧ 3<a) ∨ (n=3 ∧ 4<a)
theorem lift.hi (h:lift a n):3<a:=by rcases h with h|h;exact h.2;linarith only [h.2]
theorem lift.inc (h:lift a n) {b:ℝ} (hb:a≤b):lift b n:=by
  rcases h with ⟨n,h⟩|⟨n,h⟩;exact .inl ⟨n,h.trans_le hb⟩;exact .inr ⟨n,h.trans_le hb⟩
theorem lift.control (h:lift a n):1<force a n ∧ force a n<a-2 ∧ (n:ℝ)*force a n=2*(a-1):=by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩ <;>norm_num [force] <;> constructor <;> (try constructor) <;>linarith only [h]
theorem begin_path:path a j n 1=rail a j 0:=by simp [path]
theorem begin_arc:cruise a j n 0=rail a j 0:=by simp [cruise,trans,begin_path]
theorem crossed:path (a*t^n) (j/t) n s=path a j n (t*s):=by rw [path,path,mul_pow,div_div,mul_assoc]
theorem path_smooth (ha:a≠0) (ht:t≠0):DifferentiableAt ℝ (path a j n) t:=by
  have he:=mul_ne_zero ha (pow_ne_zero n ht)
  unfold path rail tilt deck
  simp only [mul_zero,sub_zero,zero_pow (by decide:2≠0),add_zero,one_pow,mul_one]
  fun_prop
theorem dtrans:HasDerivAt (trans a n) (force a n) 0:=by
  unfold trans;simpa only [mul_one] using ((hasDerivAt_id' 0).const_mul (force a n)).const_add 1
theorem lift.pressDrive (h:lift a n) (hj:0<j):HasDerivAt (base ∘ cruise a j n) (-Vary.drive a j (steer a j n)) 0:=by
  let A:=fun t=>a*(trans a n t)^n
  let J:=fun t=>j/trans a n t
  have h₀:trans a n 0=1:=by simp [trans]
  have ha:A 0=a:=by simp [A,h₀]
  have hv:J 0=j:=by simp [J,h₀]
  have ht:=dtrans (a:=a) (n:=n)
  have h₁:HasDerivAt A (-da a) 0:=by
    apply ((ht.pow n).const_mul a).congr_deriv
    simp only [h₀,one_pow,mul_one,h.control.2.2];unfold da;ring
  have h₂:HasDerivAt J (steer a j n-dj a j) 0:=by
    apply ((hasDerivAt_const (0:ℝ) j).div ht (h₀.trans_ne one_ne_zero)).congr_deriv
    simp [h₀,steer,dj];ring
  have hu:base ∘ cruise a j n =ᶠ[𝓝 0] fun t=>P (A t) (J t):=by
    filter_upwards [h₁.continuousAt.eventually_const_lt (show 1<A 0 by rw [ha];linarith only [h.hi]),
      h₂.continuousAt.eventually_const_lt (hj.trans_eq hv.symm)] with t h₃ h₄
    exact endpoint h₃ h₄
  have hh:=((h₁.prodMk (h₁.mul (h₂.pow 2))).prodMk
    (((h₁.const_mul 2).mul h₂).prodMk ((h₁.const_add 1).mul h₂))).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
  apply (hh.congr_of_eventuallyEq hu).congr_deriv
  simp [Vary.drive,ha,hv,da,dj];constructor <;>(try constructor) <;>ring
theorem lift.speed (h:lift a n) (hj:0<j) (hs:(rail a j 0).spark f):
    ∀ᶠ t in 𝓝[>] (0:ℝ),∀ᶠ X in 𝓝 (cruise a j n t),X.floe → X.bright f:=by
  have ha:1<a:=by linarith only [h.hi]
  have he:=endpoint ha hj
  have hh:=h.control
  have h₁:0≤steer a j n:=(mul_pos (sub_pos.mpr hh.2.1) hj).le
  have h₂:steer a j n<(a-3)*j:=mul_lt_mul_of_pos_right (by linarith only [hh.1]) hj
  have hv:=pressure (steer a j n) h.hi hj h₁ h₂
  have hc:Cold a j 0:=⟨h.hi,le_rfl,by simpa using hj,by norm_num⟩
  have hd:DifferentiableAt ℝ (cruise a j n) 0:=by
    exact (path_smooth (zero_lt_one.trans ha).ne' (by simp [trans])).comp 0 dtrans.differentiableAt
  exact arcIce (by rw [he,neg_neg];exact hv) hc.frost (he.symm ▸ (air h.hi hj).merit) hs begin_arc hd (h.pressDrive hj)
theorem join (ha:3<a) (hj:0<j) (h:(rail a j 0).spark f) (k:(rail a j 0).spark g):JoinedIn Chambers.U f g:=by
  have hh:lift a 4:=.inl ⟨rfl,ha⟩
  obtain ⟨t,h,k⟩:=((hh.speed hj h).and (hh.speed hj k)).exists
  have hp:(cruise a j 4 t).bank:=⟨le_rfl,le_rfl⟩
  obtain ⟨X,hx,h,k⟩:=(hp.dense.and_eventually (h.and k)).exists
  exact (h hx).2.2.join (k hx).2.2
end Lagoon.Bar.Break.Vary
end Chambers.Sct.Inlet
