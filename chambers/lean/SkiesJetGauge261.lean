import SkiesJetCompact261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet.Patch
variable {p d D:ℝ} {x:Patch} {e:Bool}
def sign:Bool→ℝ | true=> -1 | false=>1
def key:Bool→ℝ→Patch→ℝ | true=>room  | false=>size
def score (e:Bool) (p:ℝ) (x:Patch):=sign e/(1+Patch.time p x)
def dir (e:Bool) (hx:Terrain p x):=sign e • hx.toBase.table.drive
def rising (f:Patch→ℝ) (x v:Patch):=0<fderiv ℝ f x v
theorem Base.key_smooth (hx:Base p x):ContDiffAt ℝ 1 (key e p) x:=by
  cases e
  · exact hx.formulas.2.2.2.2.2.1
  exact hx.formulas.2.2.2.2.1
theorem Base.score_smooth (hx:Base p x):ContDiffAt ℝ 1 (score e p) x:=
  contDiffAt_const.div (contDiffAt_const.add hx.formulas.2.2.2.2.2.2) (add_pos zero_lt_one hx.time_pos).ne'
theorem Base.score_small (hx:Base p x):score e p x∈Ioo (-1) 1:=by
  unfold score
  have he:=add_pos zero_lt_one hx.time_pos
  constructor
  · apply (lt_div_iff₀ he).mpr;cases e <;> simp only [sign] <;> linarith only [hx.time_pos]
  apply (div_lt_iff₀ he).mpr;cases e <;> simp only [sign] <;> linarith only [hx.time_pos]

theorem Terrain.key_pos (hx:Terrain p x):0<key e p x:=by
  cases e
  · exact hx.size_pos
  exact hx.room_pos
theorem Terrain.rises (hx:Terrain p x):
    rising (score e p) x (dir e hx) ∧ rising (key e p) x (dir e hx) ∧
    fderiv ℝ (box p) x (dir e hx)=0 ∧ fderiv ℝ (depth p) x (dir e hx)=0:=by
  let f:=line x (dir e hx)
  have hd:Moves hx.toBase (sign e) f:=hx.toBase.motion _
  have step {s:Patch→ℝ} {v:ℝ} (hs:ContDiffAt ℝ 1 s x) (ht:HasDerivAt (s ∘ f) v 0):
      fderiv ℝ s x (dir e hx)=v:=
    ((hs.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd.go hd.val.symm).unique ht
  have ht:0<1+Patch.time p x:=add_pos zero_lt_one hx.toBase.time_pos
  have hp:=hx.power
  have hl:=hx.toBase.lam_pos
  have hv:HasDerivAt (score e p ∘ f) (p*(p+1)*lam p x/(1+Patch.time p x)^2) 0:=by
    apply ((hasDerivAt_const 0 (sign e)).div (hd.time'.const_add 1) (by rw [comp_apply,hd.val];exact ht.ne')).congr_deriv
    dsimp only [comp_apply];rw [hd.val]
    cases e <;> simp only [sign] <;>ring
  refine ⟨?_,?_,step hx.toBase.formulas.2.2.1 hd.box',step hx.toBase.formulas.2.2.2.1 hd.depth'⟩
  · rw [rising,step hx.toBase.score_smooth hv];positivity
  unfold rising
  cases e
  · change 0<fderiv ℝ (size p) x _
    rw [step hx.toBase.formulas.2.2.2.2.2.1 hd.size']
    have he:=neg_pos.mpr hx.merit
    have hf:=hx.toBase.table.sign.one
    have hj:0<h p x-1:=hx.toBase.table.Hpos
    simp only [sign,neg_one_mul];positivity
  change 0<fderiv ℝ (room p) x _
  rw [step hx.toBase.formulas.2.2.2.2.1 hd.room']
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num [sign]) (sq_pos_of_pos hl)) hx.toBase.table.neg
def gauge (e:Bool) (p c:ℝ) (F:Patch→ℝ) (x:Patch):=F x+c*score e p x
theorem gauge_up (hx:Terrain p x) (hc:0<d) {F:Patch→ℝ} (hf:ContDiffAt ℝ 1 F x)
    (hr:0≤fderiv ℝ F x (dir e hx)):
    ∀ᶠ z:Patch×ℝ in 𝓝 (x,0),0<z.2 → gauge e p d F z.1<gauge e p d F (line z.1 (dir e hx) z.2):=by
  have hh:=hx.toBase.score_smooth (e:=e)
  have hg:ContDiffAt ℝ 1 (gauge e p d F) x:=hf.add (contDiffAt_const.mul hh)
  apply local_increase (hg.hasStrictFDerivAt one_ne_zero)
  have hs:=((hf.differentiableAt one_ne_zero).hasFDerivAt.add
    ((hh.differentiableAt one_ne_zero).hasFDerivAt.const_mul d)).fderiv
  change fderiv ℝ (gauge e p d F) x=_ at hs
  rw [hs,add_apply,smul_apply,smul_eq_mul]
  exact add_pos_of_nonneg_of_pos hr (mul_pos hc hx.rises.1)
end Chambers.Skies.Median.Jet.Patch