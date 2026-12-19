import ReefTransport261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
namespace Tie
open Chambers.Affine
variable {a b r:ℝ}
open Lens (Meets)
theorem maps:∀ᶠ w in 𝓝 F,w.1=bright → 0<w.2.2 →
    (turn w).1∈Domain .right ∧ 0<(turn w).2.2*Kind.right.s ∧
    -1/A w<0 ∧ Affine.determinant (frame w)<0 ∧ Pushes (frame w) (step w) ((-1/A w) • G w) (G (turn w)):=by
  obtain ⟨h₁,_,h₂,h₃,h₄⟩:=rates
  have hr:0<rate F:=by rw [init.1];norm_num
  have ha:0<A F:=by rw [init'.1];norm_num
  have hb:0<L F:=by rw [init'.2.1];norm_num
  have hc:1/2<angle F:=by rw [init'.2.2.1];norm_num
  have hh:∀ᶠ w in 𝓝 (axis dark),0<W w.1:=
    (continuous_fst.snd.continuousAt (x:=axis dark)).eventually_const_lt black.2.2.2.2.2
  filter_upwards [h₁.eventually_const_lt hr,h₂.eventually_const_lt ha,h₃.eventually_const_lt hb,
    h₄.eventually_const_lt hc,move.eventually hh,(Domain.home white).stable] with w hr ha hb hc hh he hw ht
  have hq:Q w.1= -1/4:=by rw [hw];rfl
  have hv:V w.1= -1/4:=by rw [hw];rfl
  have hd:= (equations (τ:= -w.2.2/A w) (ne_of_lt (by linarith only [hc]:1-5*angle w<0))
    (div_pos he.large (sq_pos_of_pos ha))).2
  have hk:(turn w).1∈Domain .right:=by
    change -(1/2)<(-1/4:ℝ) ∧ (-1/4:ℝ)<0 ∧ 0<W (turn w).1+1+(-1/4)-2*(-1/4) ∧
      (-1/4:ℝ)≤(-1/4) ∧ (-1/4:ℝ)<0 ∧ 0<W (turn w).1
    exact ⟨by norm_num,by norm_num,by linarith only [hh],le_rfl,by norm_num,hh⟩
  have ht':0<(turn w).2.2*Kind.right.s:=mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos ht) ha) neg_one_lt_zero
  refine ⟨hk,ht',div_neg_of_neg_of_pos neg_one_lt_zero ha,negative ha hb hr,?_⟩
  rw [represent he hq hv,turn,hd]
  obtain ⟨hp,he⟩:=lawPE (d:=height w) (τ:=w.2.2) hr
  exact pushes ha hb hr hp he
theorem connect {f g:Coeff} (hf:Meets f .left) (hg:Meets g .right):JoinedIn U (reflect f) (-g):=by
  obtain ⟨ε,hε,hg⟩:=(hg.all black).reach black
  obtain ⟨δ,hδ,hh⟩:=radius flight (target F) hε
  obtain ⟨w,⟨he,ht,hj,hk⟩,hp,hh,hg⟩:=(((hf.all white).born white hδ).and_eventually
    (maps.and (hh.and (move.eventually hg)))).exists
  obtain ⟨ha,hb,hc,hd,hu⟩:=hp he (by simpa [Kind.s] using ht)
  have hs:=passage hu hc hd hj.target_mem
  have hv:=hg ha hb ((neg_U _).mp hs.target_mem) (little hu hc.ne hh hk)
  exact (Ascend.reflected_path _ hj).trans (hs.trans (Ascend.Basin.flipped_path _ hv.symm))
end Tie
end Chambers.Rock.Reef