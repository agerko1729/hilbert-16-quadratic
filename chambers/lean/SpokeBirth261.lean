import BendCall261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a : Pair}
private theorem h₁ : (1:ℝ)^2=1 := by norm_num
def criterion (a : Pair) :=
  -a.β*(a.g*(1-a.ρ)+2*a.c)*(1-a.ρ)+4*a.v*a.μ*(2*a.c-a.g)

theorem magnitude (h : a.Good) : ∃q:ℝ,0<q ∧ a.criterion=q*a.quantity := by
  obtain ⟨v,k,A,b,d,V,hv,hk,ha,rfl⟩ := Branch.scale_parameters h
  have hn := zero_lt_one.trans ha
  refine ⟨4*k/A,by positivity,?_⟩
  unfold quantity
  rw [show -(Branch.P v k A b d V).β=v*k*d by simp [Branch.P]]
  change _=4*k/A*Hopf.first (Branch.F v k A b d V) _
  rw [Branch.first hv hk hn.ne']
  simp [criterion,Branch.P,Branch.L]
  field_simp;ring

theorem negative_iff (h : a.Good) : a.criterion<0 ↔ a.quantity<0 := by
  obtain ⟨k,hk,he⟩ := magnitude h
  rw [he]
  exact ⟨fun hh => neg_of_mul_neg_right hh hk.le, mul_neg_of_pos_of_neg hk⟩

theorem swing_criterion (a : Pair) : a.swing.criterion= -a.criterion := by
  simp [criterion,swing];ring

theorem RailData.weak_works (h : a.RailData) (ha : angularTag (a.form 0)=1)
    (hf : a.Favourable) (hq : a.quantity<0) {y : ℝ} (hy : a.Hub 0 y) (hu : 0≤a.traceR 0 y) :
    (h.route ha).Works := by
  have hz := a.root (e:= -a.β) h₁
  have ht : tr (a.form (-a.β)) (1,0)=0 := by simp [a.rate]
  obtain ⟨R,hR,hl⟩ := Hopf.cubic hz ht (a.regular_axis h.good h₁) hq.ne
  let w := fun t : ℝ => (a.form (t-a.β),((1,0):Plane))
  have hc : Continuous w := (a.cont.comp (continuous_id.sub continuous_const)).prodMk continuous_const
  have he : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 (a.form (-a.β),((1,0):Plane))) := by
    simpa only [w,zero_sub] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hk : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,hnear⟩ := (hk.and (he.eventually (hl 1 zero_lt_one))).exists
  have hd : tr (a.form (t-a.β)) (1,0)*a.quantity<0 := by rw [axis_trace];exact mul_neg_of_pos_of_neg ht hq
  obtain ⟨G,hG,_⟩ := (hnear (a.root h₁)).2 hd
  have hm : occupied (a.form (t-a.β)) (1,0) := ⟨G,hG.1⟩
  exact h.sufficient ha hf le_rfl hy hu ht.le (.inr ht)
    (h.mark_seen ha ht ⟨a.root h₁,a.regular_axis h.good h₁,Binest.occ_present hm⟩)

end Chambers.Twin.Pair