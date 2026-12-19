import SkiesJetResonance261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet.Table
open Chambers.Affine Wheel Trine
variable {C t:ℝ} {z:ℝ→Space} {f:Coeff}
theorem affd (hh:HasDerivAt z (compact f (z t)) t) (hw:(z t).2≠0):
    HasDerivAt (affine ∘ z) ((z t).2 • vel f (affine (z t))) t:=by
  have h₁:HasDerivAt (fun t=>(z t).1.1) (compact f (z t)).1.1 t:=hh.fst.fst
  have h₂:HasDerivAt (fun t=>(z t).1.2) (compact f (z t)).1.2 t:=hh.fst.snd
  have h₃:HasDerivAt (fun t=>(z t).2) (compact f (z t)).2 t:=hh.snd
  apply ((h₁.div h₃ hw).prodMk (h₂.div h₃ hw)).congr_deriv
  unfold compact;rw [hom_affine hw];ext <;>simp <;>field_simp <;>ring
def rect (C:ℝ) (p:Plane):Plane:=(p.1/C+1,C*p.2-1)
def cell (C:ℝ) (q:Space):=site (rect C (affine q))
theorem first_cell (C:ℝ) (q:Space):(cell C q).1=Chart.Gain.Z q/C:=by
  unfold cell site rect affine Chart.Gain.Z;dsimp;rw [show 1+(C*(q.1.2/q.2)-1)=C*(q.1.2/q.2) by ring]
  simp [div_eq_mul_inv]
variable (P:Table) (h:P.Aligned) (hc:0<C)
include h hc
theorem at_rect (x:Plane):vel (P.model C).f x=C • act (zoomA C) (P.rawF (rect C x)):=by
  have he:vel (core (P.model C)) (act (zoomA C) (rect C x))=C • act (zoomA C) (P.rawF (rect C x)):=by
    rw [P.centered h hc]
    generalize rect C x=u
    ext <;>simp [vel,hom,act,zoomA,rawF,raw] <;>field_simp <;>ring
  rw [←he]
  have hg:act (zoomA C) (rect C x)=x+ -(P.model C).q:=by
    rw [(P.model C).zenith]
    change _=x+ -(-C,1/C)
    ext <;>simp [zoomA,rect,act] <;>field_simp;ring
  rw [hg]
  simpa only [act_id] using ((move (P.pos hc)).forward x).symm
theorem dcell (ht:HasDerivAt z (compact (P.model C).f (z t)) t) (hy:0<(z t).2) (hs:0<(cell C (z t)).1):
    HasDerivAt (cell C ∘ z) ((C*(z t).2) • P.dyn (cell C (z t))) t:=by
  let g:=rect C ∘ affine ∘ z
  let r:=C*(z t).2
  have hu:=affd ht hy.ne'
  rw [P.at_rect h hc] at hu
  have hv:HasDerivAt g (r • P.rawF (g t)) t:=by
    have hi:HasDerivAt (fun s=>(affine (z s)).1) ((z t).2*(C*(act (zoomA C) (P.rawF (g t))).1)) t:=hu.fst
    have hj:HasDerivAt (fun s=>(affine (z s)).2) ((z t).2*(C*(act (zoomA C) (P.rawF (g t))).2)) t:=hu.snd
    refine (((hi.div_const C).add_const 1).prodMk ((hj.const_mul C).sub_const 1)).congr_deriv ?_
    unfold r zoomA act;ext <;>simp <;>field_simp
  have hk:0<1+(g t).2:=one_div_pos.mp hs
  have h₁:HasDerivAt (fun t=>(g t).1) (r*(P.rawF (g t)).1) t:=hv.fst
  have h₂:HasDerivAt (fun t=>(g t).2) (r*(P.rawF (g t)).2) t:=hv.snd
  have hf:=(hasDerivAt_const t 1).div (h₂.const_add 1) hk.ne'
  apply (hf.prodMk ((h₁.sub_const 1).add hf)).congr_deriv
  have hd:siteD (g t) (P.rawF (g t))=P.dyn (cell C (z t)):=by
    rw [P.at_site (x:=g t) h hs];nth_rw 1 [←flow_site (g t)];exact cancelD hs _
  rw [←hd];unfold r siteD;ext <;>simp <;>ring
end Chambers.Skies.Median.Jet.Table