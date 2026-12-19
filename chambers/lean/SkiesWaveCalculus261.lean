import SkiesWavePressure261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
variable {p z e:ℝ} {x:Box}
theorem Dg (x:Box) (z:ℝ):HasDerivAt (G x) (G' x z) z:=by
  have hi:=hasDerivAt_id' z
  apply (((hi.const_sub (a x)).mul (hi.const_sub (b x))).mul (hi.const_add (c x))).congr_deriv
  simp only [G',S,T,Pi.mul_apply];ring
theorem Dm (x:Box) (z:ℝ):HasDerivAt (M p x) (M' p x z) z:=by
  have hi:=hasDerivAt_id' z
  apply (((hi.pow 2).add (hi.const_mul (T x-t p x))).add_const _).congr_deriv
  simp only [M',Nat.cast_ofNat];ring
theorem Dφ (h:G x z≠0):HasDerivAt (φ p x) (φ' p x z) z:=by
  apply (((hasDerivAt_id' z).mul (Dm x z)).div (Dg x z) h).congr_deriv
  simp only [φ',φ,Pi.mul_apply];field_simp
theorem Df (p:ℝ) (x:Box) (z:ℝ):HasDerivAt (f p x) (fz p x z) z:=by
  apply (((hasDerivAt_id' z).const_mul _).mul (Dg x z)).congr_deriv
  unfold fz;ring
theorem Dd (p:ℝ) (x:Box) (z:ℝ):HasDerivAt (d p x) (dz p x z) z:=by
  have hi:=hasDerivAt_id' z
  apply ((hi.const_mul _).mul (hi.add_const _)).congr_deriv
  unfold dz;ring
theorem Dw {A B:ℝ→ℝ} {u v s:ℝ} (ha:HasDerivAt A u s) (hb:HasDerivAt B v s):
    HasDerivAt (fun q=>W p x (A q) (B q)) (Wz p x (A s) (B s)*u+Wu p x (A s) (B s)*v) s:=by
  have hf:=(Df p x _).comp s ha
  have hd:=(Dd p x _).comp s ha
  apply ((hf.add (hd.mul hb)).add ((hb.pow 2).const_mul _)).congr_deriv
  simp only [Wz,Wu,comp_apply,Nat.cast_ofNat];ring
theorem Dψ {A B:ℝ→ℝ} {u v s:ℝ} (ha:HasDerivAt A u s) (hb:HasDerivAt B v s) (hc:G x (A s)≠0):
    HasDerivAt (fun q=>ψ p x e (A q) (B q)) (ψ' p x e (A s) (B s)*u+χ p x (A s)*v) s:=by
  have hf:=(Dφ (p:=p) hc).comp s ha
  have hd:=(Dd p x _).comp s ha
  have hg:=((ha.pow 2).const_mul (-r p)).sub (ha.const_mul e)
  apply ((hg.sub (hd.mul hf)).add (((hf.const_mul p).const_sub (τ p)).mul hb)).congr_deriv
  simp only [ψ',χ,comp_apply,Nat.cast_ofNat];ring
theorem Dt (h:Range p x) (z u:ℝ):
    HasDerivAt (fun v=>W p (along p x v) z u) (Wt p x z u) 0:=by
  have ha:=(h.dG z).const_mul (k p*z)
  have hb:=(((h.timeD.const_add z).const_mul (-r p*z)).mul_const u)
  apply ((ha.add hb).add_const _).congr_deriv
  unfold Wt;ring
end Chambers.Skies.Median.Coast.Wave