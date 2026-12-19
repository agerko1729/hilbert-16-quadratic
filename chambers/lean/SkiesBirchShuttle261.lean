import SkiesBirchPearl261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Birch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Vale (wind)
variable {a:Price} {P:Params→Prop} {i:ℝ}
theorem Cool.shrink (h:Cool p) (i:ℝ):(-wind p i).1<0:=by
  rw [Prod.fst_neg,Vale.wind_A]
  exact neg_neg_of_pos (div_pos h.broad (add_pos zero_lt_one h.pos))
theorem Cool.slide_pos (h:Cool p) (hy:0<y) (hh:y<1):0<slide p y:=
  div_pos (mul_pos hy (sub_pos.mpr hh)) (mul_pos (add_pos zero_lt_one h.pos) (add_pos h.pos hy))
theorem Cool.spring (h:Cool p):∀ᶠz in 𝓝 (code p), (form z).q=p.q → (form z).C=p.C →
    (form z).j=Ascend.ceiling (form z) (form z).A (form z).e → Cool (form z):=by
  have ha:ContinuousAt (fun z:Patch=>z.2.1) (code p):=continuousAt_snd.fst
  filter_upwards [ha.eventually_const_lt h.tall,(width_reg (code p)).continuousAt.eventually_const_lt h.broad,
    (params_cont (v:=code p) h.index h.pos).2.1.eventually_const_lt h.away] with z hz hw hb hq hC he
  let u:=form z
  have hs:Sun u:=⟨zero_lt_one.trans hz,hq.symm ▸ h.left,hq.symm ▸ h.right,hC.symm ▸ h.down,
    by rw [Params.k,hq,hC];exact h.gap⟩
  have ht:0<u.θ:=by simp only [u,Params.θ,Params.k,hq,hC];exact h.angle
  have ho:u.α=0:=by unfold Params.α;rw [height_eq hs.range,show height u (base u)=0 from sub_eq_zero.mpr he,neg_zero,zero_div]
  exact ⟨rest hs hz.le ho hb,ht,hw,hq.symm ▸ h.low⟩
theorem Floor.shuttle (h:Floor P a v p y) (hi:0< i) (hy:i<y) (hg:grade p<0):
    ∀ᶠz in 𝓝 ((code p,y),(0:ℝ)),Stop P a v (form z.1.1) z.1.2→0≤z.2→
    let r:=pearl p i y z
    Cost a (form r.1) r.2 ∧ Blaze v (form r.1) ∧ Swept (fun t=>(pearl p i y (z.1,t)).1) z.2:=by
  let b:=((code p,y),(0:ℝ))
  let G:=pearl p i y
  have he:G b=(code p,y):=shell ..
  have hv:Tendsto G (𝓝 b) (𝓝 (code p,y)):=he ▸ (pearl_reg p i y b).continuousAt.tendsto
  have ht:Tendsto (fun z:Zone×ℝ=>(z.1.1,z.2)) (𝓝 b) (𝓝 (code p,(0:ℝ))):=
    (continuousAt_fst.fst.prodMk continuousAt_snd).tendsto
  have hd:=h.cool.shrink i
  filter_upwards [hv.fst_nhds.eventually h.cool.spring,hv.snd_nhds.eventually (Iio_mem_nhds h.cost.low),
    lower h.cool hi hy h.cost.low hg (h.cost.dark h.cool.broad),
    ht.eventually (Vale.Birch.wind_track h.cool hi hg).shift,
    hv.fst_nhds.eventually ((Vale.grade_cont h.cool.index).eventually_lt_const hg),
    hv.fst_nhds.eventually (v.L_cont.continuousAt.eventually_const_lt h.act.2.2.1)] with z hs hu hh hk hn hl he hr
  let u:=form (G z).1
  let w:=form z.1.1
  have ha:u.A=w.A+z.2*(-wind p i).1:=rfl
  have hw:u.q=w.q:=rfl
  have hc:Cool u:=by
    apply hs (he.act.1.1.symm.trans h.act.1.1) (he.act.1.2.symm.trans h.act.1.2)
    have hj:=Vale.tether (-wind p i) w z.2
    change u.j-Ascend.ceiling u u.A u.e=w.j-Ascend.ceiling w w.A w.e at hj
    exact sub_eq_zero.mp (hj.trans (sub_eq_zero.mpr he.glow.ceiling.symm))
  have hC:Cost a u (G z).2:=by
    rcases hr.eq_or_lt with hx|hx
    · have hv:G z=z.1:=by rcases z with ⟨z,t⟩;change 0=t at hx;subst t;exact shell ..
      unfold u;rw [hv];exact he.cost
    have ho:=hh hx
    have hY:a.foot≤(G z).2:=he.cost.above.trans (le_add_of_nonneg_right (mul_nonneg hr (h.cool.slide_pos (hi.trans hy) h.cost.low).le))
    refine ⟨hY,hu,ho.1.le.trans he.cost.rain,fun hh=>(ho.2 hh).le.trans (he.cost.snow (hh.trans ?_))⟩
    unfold Focused.strength
    rw [hw,ha]
    exact mul_le_mul_of_nonneg_left (by linarith only [mul_neg_of_pos_of_neg hx hd]) he.glow.bank.le
  exact ⟨hC,⟨hc,⟨he.act.1,hc.quay (hC.opens hc),hl,h.act.2.2.2⟩,hn⟩,hk⟩
end Chambers.Skies.Median.Haven.Birch