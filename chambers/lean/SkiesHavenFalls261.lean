import SkiesHavenJourney261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open Peak (tail)
theorem Deck.Cneg (v:Deck):v.C/v.B^2<0:=div_neg_of_neg_of_pos
  (mul_neg_of_pos_of_neg (zero_lt_one.trans v.k) (sub_neg.mpr v.narrow)) (sq_pos_of_ne_zero v.negative.ne)
theorem Ideal.near {E:Type*} [TopologicalSpace E] {V:E→Deck} {F:E→Patch} {a:E}
    (h:Ideal v f p) (he:V a=v) (hf:F a=code p) (hc:Deck.Flow V F a):
    ∀ᶠ z in 𝓝 a,(V z).fit (form (F z))→Vale.depth (F z)=0→side (form (F z)) false→(V z).Active (form (F z)):=by
  have hh:ContinuousAt (fun z=>(V z).left) a:=by
    have hs:=hc.k;have ht:=hc.q;unfold Deck.left;fun_prop
  have ht:=hc.z.tendsto
  rw [hf] at ht
  have hi:=h.toMark.toArea.toIndex
  obtain ⟨u,hu⟩:=Vale.pin h.toMark
  have hb:∀ᶠ z in 𝓝 (code p),0<(form z).β:=
    (params_cont (v:=code p) hi h.toMark.toArea.pos).2.1.eventually_const_lt (hi.theta.trans h.toMark.toArea.back)
  filter_upwards [ht.eventually (Vale.bud_near h.toMark hu),ht.eventually hb,
    hc.L_cont.eventually_const_lt (show 0<(V a).L (form (F a)) by rw [he,hf,form_code];exact h.lift),
    hh.eventually_lt_const (show (V a).left<0 by rw [he];exact h.left)] with z hz hb hL hl hk hd ho
  have hj:=(hz hd).1
  exact ⟨hk,⟨hj.pos,hk.1 ▸ (V z).tilt,hj.toIndex.right,hk.2 ▸ (V z).Cneg,hj.pole,hb,ho⟩,hL,hl⟩
theorem Squall.falls (g:Squall v f p) (h:Ideal v f p) (hr:Cross p (vertex p) g.r):Down p g.r:=by
  refine ⟨hr,?_⟩
  have hi:=h.toMark.toArea.toIndex
  have ht:=((model_cont (v:=code p) hi).prodMk (vertex_ct hi)).tendsto.comp g.params
  change deriv (Basin.δ p (vertex p)) g.r≤0
  rw [←Vale.pace_eq hr.zero hr.ray]
  apply le_of_tendsto ((Vale.pace_cont hr.zero hr.ray).tendsto.comp (ht.prodMk_nhds g.roots))
  apply Eventually.of_forall;intro n
  change Vale.pace ((model (g.z n),vertex (g.z n)),g.x n)≤0
  have hd:=g.down n
  rw [Vale.pace_eq hd.1.zero hd.1.ray];exact hd.2
theorem Squall.seat (g:Squall v f p) (h:Ideal v f p) (hg:0<grade p):
    ∃ i:ℝ, 0 ≤ i ∧ Vale.Seat p false (-Vale.wind p i):=by
  have ha:=h.toMark
  by_cases hs:SimpleZeros (model p)
  · obtain ⟨b,hb⟩:=ha.toArea.choose_side (h.fit.1 ▸ v.tilt) hs
    obtain ⟨n,hn⟩:=(g.params.eventually (Vale.side_cont ha.toArea.toIndex hb)).exists
    rw [Vale.side_unique hn (g.joins n).1.2.1.opens] at hb
    exact ⟨0,le_rfl,.inl hb⟩
  obtain ⟨x,hx⟩:=ha.toArea.crash ha.zero ha.toArea.pos ha.positive hs
  obtain ⟨i,hi,_,hk⟩:=Vale.choose_down (b:=false) ha hx hg
  exact ⟨i,hi,.inr ⟨x,hx,hk⟩⟩
end Chambers.Skies.Median.Haven