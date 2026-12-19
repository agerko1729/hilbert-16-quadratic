import JettyLightHinge261

/-! Finite shooting to the moving
    nullcline is analytic. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire.Flex
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

variable {v:Site} {j b:ℝ} {Y:Site×ℝ→Plane}
namespace Hinge
variable {v₀:LaunchSite} (L:Hinge v Y j b)
private theorem pick {H:LaunchSite×ℝ→ℝ} (hs:AnalyticAt ℝ H (v₀,0)) (he:H (v₀,0)=0)
    (hz:fderiv ℝ H (v₀,0) (0,1)≠0):∃ y:LaunchSite→ℝ,y v₀=0 ∧ AnalyticAt ℝ y v₀ ∧ ∀ᶠ w in 𝓝 v₀,H (w,y w)=0:=by
  have hc:ContDiffAt ℝ ω H (v₀,0):=hs.contDiffAt
  have hn:(ω:WithTop ℕ∞)≠0:=by simp
  have hi:(fderiv ℝ H (v₀,0) ∘L .inr ℝ LaunchSite ℝ).IsInvertible:=by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hz),?_⟩
    ext;simp
  exact ⟨hc.implicitFunction hn hi,hc.implicitFunction_apply_self hn hi,
    (hc.contDiffAt_implicitFunction hn hi).analyticAt,(hc.eventually_apply_implicitFunction hn hi).mono (fun _ h=>h.trans he)⟩
private theorem prior {a:ℝ} {G:LaunchSite×ℝ→ℝ} {y:LaunchSite→ℝ} {δ:ℝ} (hd:0<δ)
    (hs:AnalyticAt ℝ G (v₀,0)) (he:0<deriv (fun t=>G (v₀,t)) 0) (hv:y v₀=0)
    (hy:AnalyticAt ℝ y v₀) (hk:∀ᶠ w in 𝓝 v₀,G (w,y w)=0)
    (hr:∀ b:ℝ,b<0 → ∀ᶠ w in 𝓝 v₀,∀ t∈Icc a b,G (w,t)<0):
    ∀ᶠ w in 𝓝 v₀,y w<δ ∧ G (w,y w)=0 ∧ ∀ t∈Ico a (y w),G (w,t)<0:=by
  have ht: Tendsto y (𝓝 v₀) (𝓝 0):=by rw [←hv];exact hy.continuousAt
  obtain ⟨P,hP,V,hV,h⟩:=mem_nhds_prod_iff.mp (Ascend.Motion.spread hs he)
  obtain ⟨b,d,hbd,hint⟩:=mem_nhds_iff_exists_Ioo_subset.mp hV
  filter_upwards [hP,ht.eventually_mem (isOpen_Ioo.mem_nhds hbd),ht.eventually_lt_const hd,
    hk,hr b hbd.1] with w hw hy hδ hk he'
  refine ⟨hδ,hk,fun t ht=>?_⟩
  rcases le_or_gt t b with htb|htb
  · exact he' t ⟨ht.1,htb⟩
  have hp(x:ℝ) (hx:x∈Ioo b d):0<deriv (fun t=>G (w,t)) x:=
    h (show (w,x)∈P ×ˢ V from ⟨hw,hint hx⟩)
  have hm:StrictMonoOn (fun t=>G (w,t)) (Ioo b d):=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht=>(differentiableAt_of_deriv_ne_zero (hp t ht).ne').continuousAt.continuousWithinAt)
      (fun t ht=>hp _ (interior_subset ht))
  exact (hm ⟨htb,ht.2.trans hy.2⟩ hy ht.2).trans_eq hk

structure Foot where
  time:LaunchSite→ℝ
  base:time (v,0)=0
  smooth:AnalyticAt ℝ time (v,0)
  flow:∀ᶠ w in 𝓝 (v,0),time w<L.δ ∧ L.speed (w,time w)=0 ∧ ∀ t∈Ico (-L.T) (time w),L.speed (w,t)<0

theorem foot:Nonempty L.Foot:=by
  have hD:HasDerivAt (fun s:ℝ=>(((v,0):LaunchSite),s)) (0,1) 0:=
    (hasDerivAt_const (0:ℝ) (v,(0:ℝ))).prodMk (hasDerivAt_id' (0:ℝ))
  have hf:=L.at_time L.last
  have he:=(hf.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hD).unique L.accel
  have hp:=mul_pos L.turn L.force
  obtain ⟨y,hy,hd,hh⟩:=pick hf L.still (he.trans_ne hp.ne')
  refine ⟨⟨y,hy,hd,prior L.room hf (by rw [L.accel.deriv];exact hp) hy hd hh ?_⟩⟩
  intro x hx
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have he:=ht.2.trans_lt hx
  exact (L.at_time ⟨ht.1,he.le⟩).continuousAt.eventually_lt_const (L.down t ⟨ht.1,he⟩)
namespace Foot
variable {L} (h:L.Foot)
def height(w:LaunchSite):=(L.g (w,h.time w)).2
theorem value:h.height (v,0)=b:=by rw [height,h.base,L.stop];rfl
theorem analytic:AnalyticAt ℝ h.height (v,0):=by
  have hf:ContDiffAt ℝ ω L.g ((v,0),h.time (v,0)):=by
    rw [h.base];exact (L.solve.self_of_nhds.2 0 (L.extend L.last)).1.contDiffAt
  exact ((hf.comp (f:=fun w:LaunchSite=>(w,h.time w)) (v,0)
    (contDiffAt_id.prodMk h.smooth.contDiffAt)).snd).analyticAt

theorem dips:∀ᶠ w in 𝓝 (v,0),Nonempty (Dip (j • F w.1) (Y w) (point w.1 (h.height w))):=by
  have hn:j≠0:=by intro he;have hh:=L.sign;norm_num [he] at hh
  have ht: -L.T<h.time (v,0):=by rw [h.base];exact neg_neg_of_pos L.pos
  have hy:0<h.height (v,0):=by rw [h.value];exact L.turn
  filter_upwards [L.solve,h.flow,h.smooth.continuousAt.eventually_const_lt ht,h.analytic.continuousAt.eventually_const_lt hy]
    with w hs hf ht hy
  let k:=L.g (w,h.time w)
  have hv:(vel (j • F w.1) k).2=0:=hf.2.1
  have he:k=point w.1 (h.height w):=by
    rw [scaled] at hv
    have hk: ((decode w.1).field.eval k).2=0:=(mul_eq_zero.mp hv).resolve_left hn
    apply ChamberHomoclinic.agree (p:=decode w.1) (x:=k) (y:=point w.1 (h.height w)) hy.ne' rfl
    rw [hk,point,Params.field_nullcline _ hy.ne']
  let z(t:ℝ):=L.g (w,t-L.T)
  have hi:z 0=Y w:=by simp only [z,zero_sub,hs.1]
  have hz:z (h.time w+L.T)=point w.1 (h.height w):=by simp only [z,add_sub_cancel_right];exact he
  refine ⟨⟨h.time w+L.T,by linarith only [ht],z,hi,hz,?_,?_,he ▸ hv⟩⟩
  · intro t h₀
    have hj:t-L.T∈Ioo (-L.T-L.δ) L.δ:=by constructor <;> linarith only [L.room,h₀.1,h₀.2,hf.1]
    have hd:=(hs.2 _ hj).2.scomp t ((hasDerivAt_id' t).sub_const L.T)
    rw [one_smul] at hd;exact hd
  intro t h₀
  exact hf.2.2 _ ⟨by linarith only [h₀.1],by linarith only [h₀.2]⟩
end Foot
end Hinge
end Chambers.Sct.Jump.Wire.Flex