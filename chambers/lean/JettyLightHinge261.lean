import StrandDip261
import JettyGauge261

/-! Analytic continuation of the finite
    segment from a section to the lower turn. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire.Flex
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

variable {v:Site} {j b:ℝ} {Y:Site×ℝ→Plane}
abbrev LaunchSite:=Site×ℝ
structure Hinge (v:Site) (Y:LaunchSite→Plane) (j b:ℝ) where
  q:0<1+2*v.1.1
  turn:0<b
  force:0<(decode v).R b
  sign:j^2=1
  T:ℝ
  pos:0<T
  δ:ℝ
  room:0<δ
  g:LaunchSite×ℝ→Plane
  solve:∀ᶠ w in 𝓝 (v,(0:ℝ)),g (w,-T)=Y w ∧ ∀ t∈Ioo (-T-δ) δ,
    AnalyticAt ℝ g (w,t) ∧ HasDerivAt (fun s=>g (w,s)) (vel (j • F w.1) (g (w,t))) t
  stop:g ((v,0),0)=point v b
  down:∀ t∈Ico (-T) 0,(vel (j • F v) (g ((v,0),t))).2<0

theorem hinge (hq:0<1+2*v.1.1) (hp:0<b) (hr:0<(decode v).R b) (hj:j^2=1)
    (hs:AnalyticAt ℝ Y (v,0)) (k:Dip (j • F v) (Y (v,0)) (point v b)):Nonempty (Hinge v Y j b):=by
  let D(w:LaunchSite):Flow.Data:=(Strand.encode (j • F w.1),Y w)
  have he:D (v,0)=(Strand.encode (j • F v),k.g 0):=by rw [k.left]
  have hf:AnalyticAt ℝ (fun w:LaunchSite=>j • F w.1) (v,0):=
    (show AnalyticAt ℝ (fun _ : LaunchSite=>j) (v,0) from analyticAt_const).smul ((Freg hq).comp (f:=Prod.fst) (x:=((v,0):LaunchSite)) analyticAt_fst)
  have hd:AnalyticAt ℝ D (v,0):=(Strand.smooth_code.contDiffAt.analyticAt.comp hf).prod hs
  have ho(t) (ht:t∈Icc 0 k.T):HasDerivAt k.g ((Flow.field (Strand.encode (j • F v))).eval (k.g t)) t:=by
    simpa only [Strand.encode,Flow.field_coefficients,field_eval] using k.ode _ ht
  obtain ⟨f,U,hU,δ,hδ,h₁,h₂⟩:=Flow.analytic_along (Strand.encode (j • F v)) k.pos.le ho
  let G(w:LaunchSite×ℝ):=(D w.1,w.2+k.T)
  let g:=f ∘ G
  have hg(t) (ht:t∈Icc (-k.T) 0):g ((v,0),t)=k.g (t+k.T):=by
    change f (D (v,0),t+k.T)=_
    rw [he,h₁ _ ⟨by linarith only [ht.1],by linarith only [ht.2]⟩]
  refine ⟨⟨hq,hp,hr,hj,k.T,k.pos,δ,hδ,g,?_,?_,?_⟩⟩
  · rw [←he] at hU
    filter_upwards [hd.continuousAt.eventually_mem hU,hd.eventually_analyticAt] with w hw hd
    have hj:=h₂ _ hw
    refine ⟨?_,fun t ht=>?_⟩
    · change f (D w,-k.T+k.T)=_
      rw [neg_add_cancel,hj.1]
    have hh:=hj.2 (t+k.T) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    have hp:AnalyticAt ℝ G (w,t):=(hd.comp (f:=Prod.fst) (x:=(w,t)) analyticAt_fst).prod (analyticAt_snd.add analyticAt_const)
    refine ⟨hh.1.comp (f:=G) (x:=(w,t)) hp,?_⟩
    have hh:=hh.2.scomp t ((hasDerivAt_id' t).add_const k.T)
    simpa only [g,G,D,one_smul,Strand.encode,Flow.field_coefficients,field_eval,comp_def] using hh
  · rw [hg _ ⟨neg_nonpos.mpr k.pos.le,le_rfl⟩,zero_add,k.right]
  intro t ht
  rw [hg t ⟨ht.1,ht.2.le⟩]
  exact k.down _ ⟨by linarith only [ht.1],by linarith only [ht.2]⟩

namespace Hinge
variable (L:Hinge v Y j b)
theorem extend {t:ℝ} (ht:t∈Icc (-L.T) 0):t∈Ioo (-L.T-L.δ) L.δ:=
  ⟨(sub_lt_self _ L.room).trans_le ht.1,ht.2.trans_lt L.room⟩
theorem last:(0:ℝ)∈Icc (-L.T) 0:=⟨neg_nonpos.mpr L.pos.le,le_rfl⟩
theorem first: -L.T∈Icc (-L.T) 0:=⟨le_rfl,neg_nonpos.mpr L.pos.le⟩
def speed (z:LaunchSite×ℝ):=(vel (j • F z.1.1) (L.g z)).2
theorem vertical (w:LaunchSite×ℝ):L.speed w=j*((L.g w).1*(L.g w).2+(decode w.1.1).A*(decode w.1.1).t):=by
  rw [speed,scaled,Params.field_eval];rfl
theorem current:vel (j • F v) (L.g ((v,0),0))=(j*(decode v).R b,0):=by
  rw [L.stop,scaled,point,Params.field_nullcline _ L.turn.ne'];ext <;>simp
theorem still:L.speed ((v,0),0)=0:=by rw [speed,current]
theorem at_time {t:ℝ} (ht:t∈Icc (-L.T) 0):AnalyticAt ℝ L.speed ((v,0),t):=by
  have hf:ContDiff ℝ ω (fun u:Coeff×Plane=>(vel (j • u.1) u.2).2):=by unfold vel hom;fun_prop
  have hs:ContDiffAt ℝ ω (fun z:LaunchSite×ℝ=>F z.1.1) ((v,0),t):=
    (Freg L.q).contDiffAt.comp (f:=fun z:LaunchSite×ℝ=>z.1.1) ((v,0),t) contDiffAt_fst.fst
  exact (hf.contDiffAt.comp ((v,0),t) (hs.prodMk (L.solve.self_of_nhds.2 t (L.extend ht)).1.contDiffAt)).analyticAt
theorem accel:HasDerivAt (fun t=>L.speed ((v,0),t)) (b*(decode v).R b) 0:=by
  have hd:=(L.solve.self_of_nhds.2 0 (L.extend L.last)).2
  rw [L.current] at hd
  have h₁:HasDerivAt (fun t=>(L.g ((v,0),t)).1) (j*(decode v).R b) 0:=hd.fst
  have h₂:HasDerivAt (fun t=>(L.g ((v,0),t)).2) 0 0:=hd.snd
  simp only [vertical]
  apply (((h₁.mul h₂).add_const _).const_mul j).congr_deriv
  rw [L.stop,point]
  linear_combination b*(decode v).R b*L.sign
end Hinge
end Chambers.Sct.Jump.Wire.Flex