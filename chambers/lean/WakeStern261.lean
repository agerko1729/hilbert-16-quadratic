import WakeSun261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

open Keel (line line_move linear marginA valueS)
def lever (v:Site):Site:=((0,-1),0,v.2.1,0)
def slant (v:Site) (t:ℝ):=line (lever v) (v,t)
@[simp] theorem slant₀ (v:Site):slant v 0=v:=by simp [slant,line]
theorem slantA (v:Site) (t:ℝ):(slant v t).2.1=v.2.1:=by simp [slant,line,lever]
theorem slantQ (v:Site) (t:ℝ):(slant v t).1.1=v.1.1:=by simp [slant,line,lever]
theorem slantR (v:Site) (t y:ℝ):(decode (slant v t)).R y=(decode v).R y+t*y*(v.2.1-y):=by
  simp [slant,line,lever,decode,Params.R,Params.xNull];ring
theorem slantβ (h:Water v) (t:ℝ):(decode (slant v t)).β=(decode v).β-t:=by
  have ha:0<v.2.1:=h.high.mode.1
  rw [Params.β,Params.β,slantR,show (decode (slant v t)).A=v.2.1 from slantA v t]
  change _/(1+v.2.1)=_/(1+v.2.1)-_
  field_simp;ring
theorem stern (h:Water v):Tangent v (lever v) ∧ Dropping v (lever v) ∧ fderiv ℝ valueS v (lever v)<0:=by
  have hm:marginA ∘ slant v=fun _=>marginA v:=by
    funext t
    change (decode (slant v t)).R (slant v t).2.1=_
    rw [slantA,slantR,sub_self,mul_zero,add_zero];rfl
  have speed {H:Site→ℝ} (hc:AnalyticAt ℝ H v):HasDerivAt (H ∘ slant v) (fderiv ℝ H v (lever v)) 0:=
    hc.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (linear v (lever v)) (slant₀ _).symm
  have hd:=speed (Keel.smooth_margin h.high.mode)
  rw [hm] at hd
  refine ⟨hd.unique (hasDerivAt_const ..),?_,?_⟩
  · intro _ y hy _
    have hu:=speed (smooth_R h hy.ne)
    have hh:(fun z=>(decode z).R y) ∘ slant v=fun t=>(decode v).R y+t*y*(v.2.1-y):=funext (fun t=>slantR v t y)
    rw [hh] at hu
    have he:=hu.unique ((((hasDerivAt_id' (0:ℝ)).mul_const y).mul_const (v.2.1-y)).const_add ((decode v).R y))
    rw [he,one_mul]
    exact mul_neg_of_neg_of_pos hy (sub_pos.mpr (hy.trans h.high.mode.1))
  let p:=decode v
  have hc:valueS ∘ slant v=fun t=>(p.θ-t)/(p.β-t)-p.f p.p:=by
    ext t
    have h₁:(decode (slant v t)).θ=p.θ-t:=by simp [Params.θ,Params.k,slant,line,lever,p,decode];ring
    change (decode (slant v t)).θ/(decode (slant v t)).β-(decode (slant v t)).f _=_
    rw [slantβ h,h₁]
    simp [Params.f,Params.p,Params.k,slant,line,lever,p,decode]
  have hs:=speed (Keel.smooth_score h.high)
  have hb:0<p.β:=h.back
  rw [hc] at hs
  have hi:=hasDerivAt_id' (0:ℝ)
  have hh:=hs.unique (((hi.const_sub p.θ).fun_div (hi.const_sub p.β) (by simpa using hb.ne')).sub_const (p.f p.p))
  have hm:0<p.A*p.θ:=mul_pos h.high.mode.1 h.high.bound.1.2.2.2
  have hg:(1+p.A)*p.θ<p.β:=h.excess
  rw [hh];simp only [sub_zero]
  apply div_neg_of_neg_of_pos _ (by positivity)
  linarith only [hm,hg]
end Chambers.Sct.Jump.Shoal.Wake
