import SingleSurplus261
import SingleStrict261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {f : Coeff} {m : Plane} {a : Pair} {e : ℝ}
def Strict (f : Coeff) (m : Plane) := ∀p,vel f p=0 → p≠m → tr f p<0
theorem Strict.near (h : Strict f m) (hs : SimpleZeros f) (h₀ : vel f m=0) (hi : ¬badInfinity f) :
    ∀ᶠ g in 𝓝 f, vel g m=0 → Strict g m := by
  have hl := leading_of_good_infinity hi
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections hl hs
  have hh : ∀ᶠ g in 𝓝 f, ∀ p ∈ zeros f, p ≠ m → tr g (b p g)<0 := by
    apply (Zeros.finite hl hs).eventually_all.mpr
    intro p hp
    by_cases he : p=m
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    have hc := (continuousAt_id.prodMk (hb p hp).continuous).tendsto
    rw [(hb p hp).start] at hc
    exact (hc.eventually (Zeros.tr_continuous.continuousAt.eventually_lt_const
      (h p hp he))).mono fun _ h _ => h
  have ht := (continuous_id.prodMk continuous_const : Continuous (fun g : Coeff => (g,m))).tendsto f
  filter_upwards [hh,hbij,ht.eventually (hb m h₀).unique] with g hh hb he hg p hp hn
  obtain ⟨q,hq,rfl⟩ := hb.2.2 hp
  exact hh q hq (by rintro rfl;exact hn (he hg))



theorem RailData.not_both (h : a.RailData) (ha : angularTag (a.form 0)=1) (hb : 0<a.β)
    (hf : a.quantity<0) (hs : Strict (a.form (-a.β)) (1,0)) :
    Absent (a.swing.form (-(-a.β))) (-1,0) := by
  let e := -a.β
  have hi : (1:ℝ)^2=1 := by norm_num
  have hj : (-1:ℝ)^2=1 := by norm_num
  have ht : tr (a.form e) (1,0)=0 := by simp [rate,e]
  have hn : tr (a.form e) (-1,0)<0 := by rw [rate];linarith only [hb]
  apply absent h.swing.good hj (by rw [swing_rate];exact neg_ne_zero.mpr hn.ne)
  intro K hg hu
  obtain ⟨R,hR,hh⟩ := Hopf.cubic (a.root hi) ht (a.regular_axis h.good hi) hf.ne
  have hc := a.cont.tendsto e
  have he := hc.eventually (hs.near (h.simple e) (a.root hi) (h.inf e).1)
  have hw := (hc.prodMk_nhds tendsto_const_nhds).eventually (hh R hR)
  have hv : ∀ᶠ t in 𝓝[>] e,e<t := self_mem_nhdsWithin
  obtain ⟨t,ht',hs,hG⟩ := (hv.and ((he.and hw).filter_mono nhdsWithin_le_nhds)).exists
  have hs := hs (a.root hi)
  have hn := hs (-1,0) (a.root hj) (by norm_num)
  have hm : 0<tr (a.form t) (1,0) := by rw [a.rate];linarith only [ht']
  obtain ⟨G,hG,_⟩ := (hG (a.root hi)).2 (mul_neg_of_pos_of_neg hm hf)
  have hu' : Tests.At (a.form t) (1,0) := ⟨a.root hi,a.regular_axis h.good hi,.inr ⟨G,hG.1.1.1,hG.1.2.2⟩⟩
  have hp := h.swing.powers hj (neg_lt_neg ht') (by rw [swing_rate];exact neg_pos.mpr hn) hg hu
  have hr := hp.rev.push (a.swing.swing_push (-t))
  have hh : a.swing.swing=a := by simp [Pair.swing]
  rw [hh,neg_neg,unmoved] at hr
  obtain ⟨z,hz,he,hz'⟩ := Duplex.surplus hu' hr (by norm_num) (h.inf t).1 (h.inf t).2
    ((a.angle_static t 0).trans ha) hn
  exact (hs z hz he).not_gt hz'

theorem RailData.strict (h : a.RailData) (ha : angularTag (a.form 0)=1) (hb : 0<a.β)
    (hf : a.quantity<0) (hs : Strict (a.form (-a.β)) (1,0)) : a.Pure := by
  apply h.confined ha hb hf _ (fun p hp hn => .inl (hs p hp hn))
  have hm := h.not_both ha hb hf hs
  have h₂ := a.swing_push (-a.β)
  let i : ℝ := -1
  refine ⟨fun hf => ?_,fun ha => hm.none (unmoved (-1) ▸ ha.rev.push h₂)⟩
  apply Safe.rev
  apply Safe.pull h₂
  rw [unmoved]
  apply hm.safe
  rw [Node.Focus,trace_jac,determinant_jac] at hf ⊢
  rw [←unmoved (-1),(h₂.eigenvalues _).1,(h₂.eigenvalues _).2,Node.neg_tr,Node.neg_det,neg_sq]
  exact hf
end Chambers.Twin.Pair