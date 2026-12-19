import SkiesDriftOften261
import SkiesCoastThrough261
import SkiesCoastPlain261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Unfold.Weak
open Chambers.Affine Chart
variable {f g:Coeff} {q:Plane} {a:ℝ}
def Marked (f:Coeff):=(TraceWall.weak f).Nonempty
theorem Marked.push {M:Matrix2} {u:Plane} (h:Marked f) (ha:Pushes M u f g):Marked g:=by
  obtain ⟨x,hz,hd,ht⟩:=h
  refine ⟨act M x+u,?_,hd.trans_eq (ha.eigenvalues x).2.symm,(ha.eigenvalues x).1.trans ht⟩
  rw [ha.forward,hz,act_zero]
theorem process_id (h:Rect f):process f=f:=by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩:=h
  have hs:Chart.shear f=Id2:=by simp [Chart.shear,Id2,h₄,h₅]
  have ht:Chart.offset f=0:=by simp [Chart.offset,h₁,h₂]
  rw [process,hs,ht,change_id]
theorem process_at (h:Rect f):ContinuousAt Chart.process f:=by
  have he:f 10≠0:=h.2.2.2.1.trans_ne one_ne_zero
  apply change_contAt (M:=Chart.shear) (v:=Chart.offset) _ _ continuousAt_id (shear_direct he).ne'
  · unfold Chart.shear;fun_prop
  have hh (i:Fin 12):ContinuousAt (fun g:Coeff=>g i) f:=(continuous_apply i).continuousAt
  exact ((hh 8).sub (((hh 7).mul (hh 11)).div (hh 10) he)).prodMk (hh 7)
theorem wander (h:Rect f) (hy:q.2≠0) (hm:q∈TraceWall.weak f) (ht:∃p,tr f p≠0):
    ∃G:ℝ→Coeff,G 0=f ∧ ContinuousAt G 0 ∧ ∃ᶠ t in 𝓝 (0:ℝ),Rect (G t) ∧ Marked (G t) ∧ ¬neutral (G t):=by
  let F:=glide f q.2
  have hz:F 0=f:=glide_zero _ _
  have hc:ContinuousAt F 0:=(glide_cont _ _).continuousAt
  have hv:Continuous (fun g:Coeff=>det g q):=by unfold det;fun_prop
  have hd:∀ᶠ t in 𝓝 (0:ℝ),0<det (F t) q:=hc.eventually (hz.symm ▸ hv.continuousAt.eventually_const_lt hm.2.1)
  have hs:∀t,F t 10≠0:=fun _=>((mixed _ _ _).trans h.2.2.2.1).trans_ne one_ne_zero
  refine ⟨process ∘ F,by rw [comp_apply,hz,process_id h],(hz.symm ▸ process_at h).comp hc,?_⟩
  apply ((often (clear h hy hm.1 hm.2.2) ht).and_eventually hd).mono
  rintro t ⟨hn,hd⟩
  have ha:Pushes (Chart.shear (F t)) (Chart.offset (F t)) (F t) (process (F t)):=
    change_spec _ _ _ (shear_direct (hs t)).ne'
  have he:Marked (F t):=⟨q,(still f q t).1.trans hm.1,hd,(still f q t).2.trans hm.2.2⟩
  exact ⟨processed (hs t) ((raw _ _ _).trans h.2.2.1),he.push ha,mt ha.inverse.orbital.carry_neutral hn⟩
end Chambers.Unfold.Weak