import JettyLinear261
import JettyEdge261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
def envelope (v:Space) (y:ℝ):=|err v y|+|rest v y|+|lag v|+|B v/N v|+|edge v y|
def Bounded (v:Space) (U M:ℝ):=∀ y∈Icc 0 U,envelope v y<M
variable {U M:ℝ}
theorem Bounded.get (h:Bounded v U M) (hy:y∈Icc 0 U):|err v y|<M ∧ |rest v y|<M ∧
    |lag v|<M ∧ |B v/N v|<M ∧ |edge v y|<M:=by
  have h₀:=h _ hy
  unfold envelope at h₀
  have h₁:=abs_nonneg (err v y);have h₂:=abs_nonneg (rest v y);have h₃:=abs_nonneg (lag v)
  have h₄:=abs_nonneg (B v/N v);have h₅:=abs_nonneg (edge v y)
  repeat' constructor
  all_goals linarith only [h₀,h₁,h₂,h₃,h₄,h₅]
namespace Basis
variable (h:Basis v)
include h
theorem env_reg (he:e v=0) (y:ℝ):ContinuousAt (fun z:Space×ℝ=>envelope z.1 z.2) (v,y):=by
  obtain ⟨hN,hB,ht,hl⟩:=h.rates
  have hp:=zero_lt_one.trans h.size
  have hk:0<H v*(H v+(1+H v)*e v):=by rw [he,mul_zero,add_zero];exact mul_pos h.lo h.lo
  have hR:ContinuousAt R v:=by unfold R H e r;fun_prop (disch:=exact hk.ne')
  unfold envelope err rest edge g H r e
  fun_prop (disch:=positivity)
theorem bounded (he:e v=0) (U:ℝ):∃ M>1,∀ᶠ w in 𝓝 v,Bounded w U M:=by
  have hv:Continuous (envelope v):=by unfold envelope err rest edge;fun_prop
  obtain ⟨M,hM⟩:=(isCompact_Icc.image hv (s:=Icc 0 U)).bddAbove
  refine ⟨max M 1+1,lt_of_le_of_lt (le_max_right ..) (lt_add_one _),?_⟩
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro y hy
  exact (h.env_reg he y).eventually_lt_const
    (((hM (mem_image_of_mem _ hy)).trans (le_max_left ..)).trans_lt (lt_add_one _))
theorem turn_bound (hU:1<U) (he:0<e v) (hm:Bounded v U M) (j:Wing v l u):
    |u-N v|<e v*M ∧ |j.X u-edge v u|<e v*(M+M^2):=by
  have hu:=zero_lt_one.trans j.top
  obtain ⟨_,ha,hb,hc,_⟩:=hm.get (show u⁻¹∈Icc 0 U from ⟨(inv_pos.mpr hu).le,(inv_lt_one_of_one_lt₀ j.top).le.trans hU.le⟩)
  have h₀:|u-N v|<e v*M:=by
    rw [show u-N v= -(e v*rest v u⁻¹) by linarith only [h.peak j],abs_neg,abs_mul,abs_of_pos he]
    exact mul_lt_mul_of_pos_left ha he
  have h₁:|j.X u|<e v*M:=by
    rw [j.high,turn,abs_div,abs_neg,abs_of_pos hu,show g v=lag v*e v from rfl,abs_mul,abs_of_pos he]
    exact (div_le_self (mul_nonneg (abs_nonneg _) he.le) j.top.le).trans_lt
      ((mul_lt_mul_of_pos_right hb he).trans_eq (mul_comm ..))
  have h₂:|edge v u|≤M*(e v*M):=by
    rw [show edge v u= -(B v/N v*(u-N v)) by have := (zero_lt_one.trans h.size).ne';unfold edge;field_simp;ring,abs_neg,abs_mul]
    exact mul_le_mul hc.le h₀.le (abs_nonneg _) (le_trans (abs_nonneg _) hc.le)
  exact ⟨h₀,(abs_sub ..).trans_lt (by linarith only [h₁,h₂])⟩
end Basis
end Chambers.Jetty.Triangle