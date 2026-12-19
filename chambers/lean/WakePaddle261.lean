import WakeFollow261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

variable {d:Site} {g:Site→ℝ}
open Keel (marginA smooth_margin line linear line_move Clears valueS)
open ChamberTimeIntegral (Column jDir)
def paddle (d:Site) (u:Site×ℝ):Site:=line d u+(marginA u.1-marginA (line d u)) • vector jDir
@[simp] theorem begin (d v:Site):paddle d (v,0)=v:=by simp [paddle,line]
theorem move (h:Water v) (d:Site):Fade.Move v (paddle d):=by
  have hg:=line_move v d
  have hc:=smooth_margin h.high.mode
  have hf:AnalyticAt ℝ (fun u:Site×ℝ=>marginA u.1) (v,0):=hc.comp (f:=Prod.fst) (x:=(v,0)) (by apply ContDiffAt.analyticAt;fun_prop)
  have hh:AnalyticAt ℝ marginA (line d (v,0)):=by rw [hg.home];exact hc
  exact ⟨hg.reg.add ((hf.sub (hh.comp hg.reg)).smul analyticAt_const),.of_forall (begin d)⟩
theorem step₁ (d:Site) (z:Site×ℝ):(paddle d z).1=z.1.1+z.2 • d.1:=by simp [paddle,line,vector,jDir]
theorem step₂ (d:Site) (z:Site×ℝ):(paddle d z).2.1=z.1.2.1+z.2*d.2.1:=by simp [paddle,line,vector,jDir]
theorem step₃ (d:Site) (z:Site×ℝ):(paddle d z).2.2.1=z.1.2.2.1+z.2*d.2.2.1:=by simp [paddle,line,vector,jDir]
theorem balanced (d:Site) (z:Site×ℝ):marginA (paddle d z)=marginA z.1:=by
  have hu (v:Site) (t:ℝ):marginA (v+t • vector jDir)=marginA v+t:=by
    simp [marginA,decode,Params.R,Params.xNull,vector,jDir];ring
  rw [paddle,hu];ring
theorem weak (h:Water v) (d:Site) (t:ℝ):(decode (paddle d (v,t))).α=0:=by
  have hi:marginA v=0:=Form.root h.high.mode h.weak
  change -marginA (paddle d (v,t))/_=0
  rw [balanced,hi,neg_zero,zero_div]
theorem strong (h:Place v) (hu:(decode (paddle d (v,x))).indefinite):0<(decode (paddle d (v,x))).α:=by
  apply div_pos _ (add_pos one_pos hu.1)
  change 0< -marginA (paddle d (v,x))
  rw [balanced]
  exact (div_pos_iff_of_pos_right (add_pos one_pos h.1.1)).mp h.2.2.2.2
def Tangent (v d:Site):=fderiv ℝ marginA v d=0
theorem tangent (h:Water v) {X:Column} (he:Fade.tangent (decode v) X):Tangent v (vector X):=by
  have hh:∀ᶠ t in 𝓝 (0:ℝ),marginA (Fade.slide X (v,t))=marginA v:=by
    have ha:0<(Fade.slide X (v,0)).2.1:=by rw [Fade.begin];exact h.high.mode.1
    filter_upwards [(Fade.derivative he).continuousAt.snd.fst.eventually_const_lt ha] with t ht
    exact Fade.roots h.high.mode.2.2.1 h.high.mode.1 ht
  have hv:=(smooth_margin h.high.mode).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (Fade.derivative he) (Fade.begin _ _).symm
  exact hv.unique ((hasDerivAt_const ..).congr_of_eventuallyEq hh)
theorem derivative (h:Water v) (he:Tangent v d):HasDerivAt (fun t=>paddle d (v,t)) d 0:=by
  have hd:=linear v d
  have hm:=(smooth_margin h.high.mode).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (line_move v d).home.symm
  rw [he] at hm
  simpa [paddle] using hd.fun_add ((hm.const_sub (marginA v)).smul_const (vector jDir))
theorem rate (h:Water v) (he:Tangent v d) (hg:AnalyticAt ℝ g v):
    deriv (fun t=>g (paddle d (v,t))) 0=fderiv ℝ g v d:=
  (hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (derivative h he) (begin d v).symm).deriv
theorem rising (h:Water v) (he:Tangent v d) (hg:AnalyticAt ℝ g v) (hi:0<fderiv ℝ g v d):
    ∀ᶠ z:Site×ℝ in 𝓝 (v,0),0<z.2 → g z.1<g (paddle d z):=by
  have hu:deriv (fun t=> -g (paddle d (v,t))) 0<0:=by
    simpa using neg_neg_of_pos (hi.trans_eq (rate h he hg).symm)
  exact ((move h d).lower hg.neg hu).mono fun _ h ht=>neg_lt_neg_iff.mp (h ht)
def Dropping (v d:Site):=¬Wet v → ∀ y:ℝ,y<0 → (decode v).R y=0 →
    fderiv ℝ (fun z:Site=>(decode z).R y) v d<0
theorem smooth_R (h:Water v) (hy:y≠0):AnalyticAt ℝ (fun z:Site=>(decode z).R y) v:=by
  have hq:0<v.1.1:=h.high.mode.2.2.1
  unfold Params.R Params.xNull decode
  apply ContDiffAt.analyticAt;fun_prop (disch:=positivity)
theorem falls (h:Water v) (he:Tangent v d) (hh:Dropping v d):Falling v (paddle d):=by
  intro hn y hy hz
  exact (rate h he (smooth_R h hy.ne)).trans_lt (hh hn y hy hz)
theorem fall (h:Water v) {X:Column} (he:Fade.tangent (decode v) X) (hy:y<0):
    fderiv ℝ (fun z:Site=>(decode z).R y) v (vector X)=changeR (decode v) X y:=
  ((smooth_R h hy.ne).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (Fade.derivative he) (Fade.begin _ _).symm).unique
    (Fade.rate hy.ne he)
end Chambers.Sct.Jump.Shoal.Wake
