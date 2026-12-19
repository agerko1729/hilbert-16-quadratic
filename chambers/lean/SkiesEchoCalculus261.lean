import SkiesEchoPressure261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Echo
variable {p z e:ℝ} {x:Box}
theorem Dm (x:Box) (z:ℝ):HasDerivAt (M p x) (M' p x z) z:=by
  have hi:=hasDerivAt_id' z
  apply ((hi.sub_const (b x)).mul ((hi.const_mul (ν p x)).add_const _)).congr_deriv
  unfold M' hinge;ring
theorem Dj (h:c x+z≠0):HasDerivAt (J x) (J' x z) z:=by
  have hi:=hasDerivAt_id' z
  apply ((hi.pow 3).div (hi.const_add (c x)) h).congr_deriv
  simp only [J',Nat.cast_ofNat,Pi.pow_apply];ring
theorem Dφ (h:G x z≠0):HasDerivAt (φ p x) (φ' p x z) z:=by
  apply (((hasDerivAt_id' z).mul (Dm x z)).div (Dg x z) h).congr_deriv
  simp only [φ',φ,Pi.mul_apply];field_simp
theorem Dψ {A B:ℝ→ℝ} {u v s:ℝ} (ha:HasDerivAt A u s) (hb:HasDerivAt B v s) (hc:G x (A s)≠0):
    HasDerivAt (fun q=>ψ p x e (A q) (B q)) (ψ' p x e (A s) (B s)*u+χ p x (A s)*v) s:=by
  have hf:=(Dφ (p:=p) hc).comp s ha
  have hd:=(Dd p x _).comp s ha
  have he:c x+A s≠0:=right_ne_zero_of_mul hc
  have hj:=((Dj he).comp s ha).const_mul (r p*β p x)
  have hg:=(((ha.pow 2).const_mul (-r p*δ p x)).add (ha.const_mul e)).sub hj
  apply ((hg.sub (hd.mul hf)).add (((hf.const_mul p).const_sub (τ p*ν p x)).mul hb)).congr_deriv
  simp only [ψ',χ,comp_apply,Nat.cast_ofNat];ring
theorem Dt (h:Force p x) (z u:ℝ):
    HasDerivAt (fun v=>W p (along p x v) z u) (Wt p x z u) 0:=by
  have ha:=(h.dG z).const_mul (k p*z)
  have hb:=(((h.timeD.const_add z).const_mul (-r p*z)).mul_const u)
  apply ((ha.add hb).add_const _).congr_deriv
  unfold Wt;ring
end Chambers.Skies.Median.Coast.Wave.Echo