import CoveArc261

/-! Mechanical variational equation for smooth
    solution families in physical time. -/
open Set Filter Topology
open ChamberAffineAct
open ChamberAffineSmall (H P)
open ChamberAffineMotion (X Y aux)
noncomputable section
namespace ChamberAffineSlow
variable {r K:ℝ}
abbrev Plane:=ℝ×ℝ
variable {z k t:ℝ}
theorem chain {H:ℝ→ℝ→ℝ} {p q:ℝ→ℝ} {s d:ℝ}
    (hp:HasDerivAt p 1 0) (hq:HasDerivAt q z 0)
    (hc:DifferentiableAt ℝ (Function.uncurry H) (p 0,q 0))
    (hr:HasDerivAt (fun x=>H x (q 0)) s (p 0)) (hz:HasDerivAt (H (p 0)) d (q 0)):
    HasDerivAt (fun x=>H (p x) (q x)) (d*z+s) 0:=by
  have he:=hc.hasFDerivAt
  have h₁:HasDerivAt (fun x:ℝ=>(x,q 0)) (1,0) (p 0):=(hasDerivAt_id' _).prodMk (hasDerivAt_const ..)
  have h₂:HasDerivAt (fun x:ℝ=>(p 0,x)) (0,1) (q 0):=(hasDerivAt_const ..).prodMk (hasDerivAt_id' _)
  have ha:=(he.comp_hasDerivAt_of_eq _ h₁ rfl).unique hr
  have hb:=(he.comp_hasDerivAt_of_eq _ h₂ rfl).unique hz
  refine (he.comp_hasDerivAt_of_eq _ (hp.prodMk hq) rfl).congr_deriv ?_
  rw [show ((1,z):Plane)=z • (0,1)+(1,0) by simp,map_add,map_smul,hb,ha,smul_eq_mul,mul_comm]

private theorem mixed {f : Plane → Plane} {w : Plane} {ψ : ℝ → Plane} {t : ℝ} {u v : Plane}
    (hs : ContDiffAt ℝ 2 f w) (dψ : HasDerivAt ψ u t) (e : ψ t = w) :
    HasDerivAt (fun s => fderiv ℝ f (ψ s) v) (fderiv ℝ (fderiv ℝ f) w u v) t := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) w := hs.fderiv_right (by norm_num)
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq t dψ e.symm
  simpa only [Function.comp_apply,map_zero,add_zero] using hd.clm_apply (hasDerivAt_const t v)


def rhs (r K s:ℝ) (u:Plane):Plane:=(s*X r K u.1 u.2,s*Y r u.1 u.2)
def column (g:Plane→Plane) (t:ℝ):=fderiv ℝ g (0,t) (1,0)
def zeta (g:Plane→Plane) (t:ℝ):=(column g t).1
def velo (g:Plane→Plane) (t:ℝ):=(column g t).2
theorem vary {a:Arc r K} {g:Plane→Plane} {p Q S:ℝ→ℝ}
    (hp:HasDerivAt p 1 0) (hq:HasDerivAt Q (Kr r K) 0) (hs:HasDerivAt S k 0)
    (hp':p 0=r) (hq':Q 0=K) (hs':S 0=a.κ t) (hg:g (0,t)=(a.z t,a.v t))
    (hc:ContDiffAt ℝ 2 g (0,t))
    (he:∀ᶠ u in 𝓝 (0:ℝ),HasDerivAt (fun s=>g (u,s)) (rhs (p u) (Q u) (S u) (g (u,t))) t):
    a.Vary (zeta g) (velo g) t k:=by
  have hh:IsSymmSndFDerivAt ℝ g (0,t):=hc.isSymmSndFDerivAt (by simp)
  have h₁:=(hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) t)
  have h₂:=(hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id' t)
  have hm:=mixed (v:=(1,0)) hc h₂ rfl
  have hn:=mixed (v:=(0,1)) hc h₁ rfl
  rw [hh (0,1) (1,0)] at hm
  have heq:(fun u=>fderiv ℝ g (u,t) (0,1))=ᶠ[𝓝 (0:ℝ)] (fun u=>rhs (p u) (Q u) (S u) (g (u,t))):=by
    filter_upwards [he,h₁.continuousAt.eventually (hc.eventually (by simp))] with u hu hd
    exact ((hd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id' t)) rfl).unique hu
  have hf:HasDerivAt (fun u=>g (u,t)) (column g t) 0:= (hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq _ h₁ rfl
  have hz:HasDerivAt (fun u=>(g (u,t)).1) (zeta g t) 0:=hf.fst
  have hv:HasDerivAt (fun u=>(g (u,t)).2) (velo g t) 0:=hf.snd
  have hi: -(p 0)<(g (0,t)).1:=by rw [hp',hg];exact (a.side t).1
  have ht:Range (p 0):=hp'.symm ▸ a.range
  have ha:0<(g (0,t)).1+p 0:=by linarith only [hi]
  have hb:=ht.den
  have hu:=chain (H:=P) hp hz (by unfold Function.uncurry P;fun_prop (disch:=positivity)) (dr_P ht hi) (dz_P ht hi)
  have hw:=chain (H:=G) hp hz (by unfold Function.uncurry G;fun_prop (disch:=positivity)) (dr_G hi) (dz_G hi)
  have hd:=(hs.fun_mul ((hv.fun_sub hq).fun_add hu)).prodMk (hs.fun_mul (hw.fun_neg.fun_mul hv))
  have hk:=hn.unique (hd.congr_of_eventuallyEq heq)
  rw [hk] at hm
  simp only [hp',hq',hs',hg] at hm
  refine ⟨HasDerivAt.congr_deriv (f:=zeta g) hm.fst ?_,HasDerivAt.congr_deriv (f:=velo g) hm.snd ?_⟩
  all_goals dsimp only [Arc.F,Arc.V,X,Y];ring
end ChamberAffineSlow
