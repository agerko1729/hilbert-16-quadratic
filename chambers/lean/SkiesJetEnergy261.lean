import SkiesJetMove261

/-! A closed-form antiderivative for the scaled mechanical
potential, including its moving-endpoint variation. -/
open Set Filter Function
noncomputable section
namespace Chambers.Skies.Median.Jet.Patch
variable {p m:ℝ} {x:Patch} {f:ℝ→Patch}
def T (x:Patch):=x.2.2+1-(x.1-1)-(x.2.1-1)
theorem Moves.T' {hx:Base p x} (hf:Moves hx m f):HasDerivAt (T ∘ f) (m*hx.table.deltaT) 0:=by
  apply (((hf.dc.add_const 1).sub (hf.dA.sub_const 1)).sub (hf.dB.sub_const 1)).congr_deriv
  rw [←hx.table.changes.2.2];ring
def P4 (V S T c:ℝ) (X:ℝ):=V*(X-1)+S*(X-1)^2+T*(X-1)^3+c*(X-1)^4
def W4 (p V S T c:ℝ) (X:ℝ):=
  (-V+S-T+c)/(2*p)+(V-2*S+3*T-4*c)/(2*p+1)*X+(S-3*T+6*c)/(2*p+2)*X^2+
    (T-4*c)/(2*p+3)*X^3+c/(2*p+4)*X^4
def W4' (p V S T c:ℝ) (X:ℝ):=
  (V-2*S+3*T-4*c)/(2*p+1)+2*(S-3*T+6*c)/(2*p+2)*X+
    3*(T-4*c)/(2*p+3)*X^2+4*c/(2*p+4)*X^3
def primitive (p:ℝ) (x:Patch) (X:ℝ):=X^(2*p)*W4 p (V x) (S x) (T x) 1 X
def potential (p:ℝ) (x:Patch) (X:ℝ):=X^(2*p)/X*P4 (V x) (S x) (T x) 1 X
theorem expansion (x:Patch) (X:ℝ):P4 (V x) (S x) (T x) 1 X=(X-1)*(X-x.1)*(X-x.2.1)*(X+x.2.2):=by
  unfold P4 V S T;ring
theorem invert (hp:0<p) (a b c d X:ℝ):2*p*W4 p a b c d X+X*W4' p a b c d X=P4 a b c d X:=by
  unfold P4 W4 W4';field_simp;ring
theorem apply4 {A B C X:ℝ→ℝ} {a b c y t:ℝ} (ha:HasDerivAt A a t) (hb:HasDerivAt B b t)
    (hc:HasDerivAt C c t) (hx:HasDerivAt X y t):
    HasDerivAt (fun z=>W4 p (A z) (B z) (C z) 1 (X z))
      (W4 p a b c 0 (X t)+W4' p (A t) (B t) (C t) 1 (X t)*y) t:=by
  have h₁:=((((ha.neg.add hb).sub hc).add_const 1).div_const (2*p))
  have h₂:=(((((ha.sub (hb.const_mul 2)).add (hc.const_mul 3)).sub_const (4*1)).div_const (2*p+1)).mul hx)
  have h₃:=((((hb.sub (hc.const_mul 3)).add_const (6*1)).div_const (2*p+2)).mul (hx.pow 2))
  have h₄:=(((hc.sub_const (4*1)).div_const (2*p+3)).mul (hx.pow 3))
  have h₅:=(hx.pow 4).const_mul (1/(2*p+4))
  refine ((((h₁.add h₂).add h₃).add h₄).add h₅).congr_deriv ?_
  unfold W4 W4';dsimp;ring
theorem derive {f:ℝ→Patch} {X:ℝ→ℝ} {a b c y t:ℝ} (hp:0<p)
    (ha:HasDerivAt (V ∘ f) a t) (hb:HasDerivAt (S ∘ f) b t) (hc:HasDerivAt (T ∘ f) c t)
    (hx:HasDerivAt X y t) (hz:0<X t):
    HasDerivAt (fun u=>primitive p (f u) (X u)) ((X t)^(2*p)*W4 p a b c 0 (X t)+potential p (f t) (X t)*y) t:=by
  apply ((hx.rpow_const (p:=2*p) (.inl hz.ne')).mul (apply4 ha hb hc hx)).congr_deriv
  rw [Real.rpow_sub_one hz.ne'];unfold potential
  rw [←invert hp];simp only [comp_apply];field_simp;ring
theorem fixed (hp:0<p) : D (primitive p x) (potential p x):=by
  intro X hx
  apply (derive (f:=fun _=>x) hp (hasDerivAt_const ..) (hasDerivAt_const ..) (hasDerivAt_const ..)
    (hasDerivAt_id' X) hx).congr_deriv
  unfold W4;ring
end Chambers.Skies.Median.Jet.Patch