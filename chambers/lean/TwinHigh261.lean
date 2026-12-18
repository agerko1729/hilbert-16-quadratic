import TwinReal261
import TwinWalk261

/-! A global section of the two-source nodal region with
no affine saddle. The leading coefficient transverse to the
secant can always be taken sufficiently negative. -/
open Set
noncomputable section
namespace Chambers.Twin.Pair
variable (a : Pair) {e t z : ℝ}

def shift (c : ℝ) := { a with c := c }
def floor (e : ℝ) := -(a.v*a.μ^2+a.β*a.μ+(e+a.B*a.ρ)^2/(4*a.A))
def net (e : ℝ) := a.shift (a.floor e-1)
def highTop := (a.net a.height).form a.height

theorem without (h : a.Good) : (a.shift z).Without e ↔ z < a.floor e := by
  have hh : 0 < 4*a.A := mul_pos (by norm_num) (a.A_pos h)
  have he := div_mul_cancel₀ ((e+a.B*a.ρ)^2) hh.ne'
  change (e+a.B*a.ρ)^2+4*(a.v*a.μ^2+a.β*a.μ+z)*a.A < 0 ↔ _
  unfold floor
  constructor
  · intro hv
    apply lt_of_mul_lt_mul_right _ hh.le
    linarith only [he,hv]
  intro hv
  linarith only [he,mul_lt_mul_of_pos_right hv hh]

theorem net_good (h : a.Good) (hn : a.Nodes e) : (a.net e).Leading e :=
  ⟨h,(a.without h).mpr (sub_lt_self _ zero_lt_one),hn⟩

theorem nodes_high (h : a.Good) : a.Nodes a.height := by
  intro i hi
  have hg := mul_pos h.1 h.2.1
  have hv := mul_pos hg (a.width (i:=-i) h (by simpa using hi))
  have he : 1+4*(a.g*a.v) ≤ a.height+a.β*i := by
    unfold height
    rcases sq_eq_one_iff.mp hi with rfl|rfl <;> linarith only [le_abs_self a.β,neg_le_abs a.β]
  have hd : 8*a.g*a.v*i*(i-a.ρ) < 16*(a.g*a.v) := by
    linarith only [hv,congrArg (fun k : ℝ => a.g*a.v*k) hi]
  have ht : 0 < a.height+a.β*i := by linarith only [he,hg]
  exact ⟨ht,by nlinarith only [he,hd,ht,hg,sq_nonneg (1-4*(a.g*a.v))]⟩

theorem nodes_mono (hn : a.Nodes e) (he : e ≤ t) : a.Nodes t := by
  intro i hi
  obtain ⟨hv,hw⟩ := hn _ hi
  refine ⟨by linarith only [he,hv],?_⟩
  nlinarith only [he,hv,hw]

theorem drop (h : a.Leading e) : JoinedIn U (a.form e) ((a.net e).form e) := by
  let F := fun t => (a.shift (mix a.c (a.floor e-1) t)).form e
  have hc : Continuous F := by
    apply continuous_pi; intro i;fin_cases i <;> simp [F,shift,form,mix] <;> fun_prop
  have hu : a.c < a.floor e := (a.without h.1).mp h.2.1
  refine JoinedIn.ofLine hc.continuousOn (by simp [F,mix0,shift]) (by simp [F,net,mix1]) ?_
  rintro _ ⟨t,ht,rfl⟩
  refine leading_mem _ ⟨h.1,(a.without h.1).mpr ?_,h.2.2⟩
  have hb := blend (sub_pos.mpr hu) zero_lt_one ht
  unfold mix at hb ⊢; linarith only [hb]

theorem net_line (h : a.Good) (hn : a.Nodes e) (ht : e ≤ t) :
    JoinedIn U ((a.net e).form e) ((a.net t).form t) := by
  let F := fun t => (a.net t).form t
  have hc : Continuous F := by
    apply continuous_pi; intro i;fin_cases i <;> simp [F,net,shift,floor,form] <;> fun_prop
  have hh : ∀ x ∈ Icc e t, F x ∈ U := by
    intro x hx
    exact (a.net x).leading_mem (e:=x) (a.net_good h (a.nodes_mono hn hx.1))
  change JoinedIn U (F e) (F t)
  exact interval hc ht hh

theorem to_high (h : a.Leading e) : JoinedIn U (a.form e) a.highTop := by
  apply (a.drop h).trans
  rcases le_total e a.height with hh|hh
  · exact a.net_line h.1 h.2.2 hh
  exact (a.net_line h.1 (a.nodes_high h.1) hh).symm

def seed : Pair := ⟨1,1,0,0,0,0⟩

theorem high_join (h : a.Good) : JoinedIn U a.highTop seed.highTop := by
  let w := fun t : ℝ => (⟨mix 1 a.g t,mix 1 a.v t,t*a.ρ,t*a.μ,t*a.β,t*a.c⟩ : Pair)
  have hw (t : ℝ) (ht : t ∈ Icc 0 1) : (w t).Good := by
    refine ⟨blend zero_lt_one h.1 ht,blend zero_lt_one h.2.1 ht,?_⟩
    change (t*a.ρ)^2 < _
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [ht.1,ht.2])).trans_lt h.2.2
  have he : w 0 = seed := by simp [w,seed,mix0]
  have he' : w 1 = a := by simp [w,mix1]
  let F := fun t => (w t).highTop
  have hc : ContinuousOn F (Icc 0 1) := by
    intro t ht
    have hn := ((w t).A_pos (hw t ht)).ne'
    have ha : Continuous (fun t => (w t).A) := by unfold A w mix; fun_prop
    have hb : Continuous (fun t => (w t).B) := by unfold B w mix; fun_prop
    have hq : Continuous (fun t => (w t).height) := by unfold height w mix; fun_prop
    have hc : ContinuousAt (fun t => (w t).floor (w t).height) t := by
      unfold floor
      have hm : Continuous (fun t => (w t).μ) := by unfold w; fun_prop
      have hv : Continuous (fun t => (w t).v) := by unfold w mix; fun_prop
      have hk : Continuous (fun t => (w t).β) := by unfold w; fun_prop
      have hr : Continuous (fun t => (w t).ρ) := by unfold w; fun_prop
      fun_prop (disch := positivity)
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro i; fin_cases i <;> simp [F,highTop,net,shift,form]
    all_goals first | exact continuousAt_const | exact hq.continuousAt | exact hc.sub continuousAt_const | unfold w mix;fun_prop
  symm
  refine JoinedIn.ofLine hc (by simp [F,he]) (by simp [F,he']) ?_
  rintro _ ⟨t,ht,rfl⟩
  exact leading_mem _ ((w t).net_good (hw t ht) ((w t).nodes_high (hw t ht)))

end Chambers.Twin.Pair
