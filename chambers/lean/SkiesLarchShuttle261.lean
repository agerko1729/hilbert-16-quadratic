import SkiesLarchCompact261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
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

open Birch (fee moss moss_reg width_reg pearl pearl_reg shell slide)
open Vale (wind)
variable {a:Price} {P:Params→Prop}
theorem fee_reg (h:Bank p) (hy:0<y):ContDiffAt ℝ 1 (fun z:Zone=>fee (form z.1) z.2) (code p,y):=
  (moss_reg h.toRest.toSun hy).div (((width_reg (code p)).comp (code p,y) contDiffAt_fst).pow 6) (pow_pos h.broad _).ne'

theorem lower (h:Bank p) (hy:0<y) (hz:y<1) (hg:0<grade p) (hm:moss p y<0):
    ∀ᶠ z in 𝓝 ((code p,y),(0:ℝ)),0<z.2→
    fee (form (pearl p 1 y z).1) (pearl p 1 y z).2<fee (form z.1.1) z.1.2:=by
  let b:=((code p,y),(0:ℝ))
  let F:=pearl p 1 y
  have hv:ContDiffAt ℝ 1 F b:=pearl_reg p 1 y b
  have he:F b=(code p,y):=shell ..
  have ha:=fee_reg h hy
  rw [←he] at ha
  have ha:=Duets.OneEach.Glow.less (ha.comp b hv) (fee_D h hy hz hz hg hm)
  filter_upwards [ha] with z hz hs
  simpa only [comp_apply,F,shell] using hz hs
theorem Bank.slide_pos (h:Bank p) (hy:0<y) (hh:y<1):0<slide p y:=
  div_pos (mul_pos hy (sub_pos.mpr hh)) (mul_pos (add_pos zero_lt_one h.pos) (add_pos h.pos hy))
theorem Bank.spring (h:Bank p):∀ᶠz in 𝓝 (code p),
    (form z).j=Ascend.ceiling (form z) (form z).A (form z).e → Bank (form z):=by
  have ha:ContinuousAt (fun z:Patch=>z.2.1) (code p):=continuousAt_snd.fst
  have hh:ContinuousAt (fun z:Patch=>1+4*(form z).k*(form z).C) (code p):=by unfold Params.k Basin.form;fun_prop
  filter_upwards [ha.eventually_const_lt h.tall,(width_reg (code p)).continuousAt.eventually_const_lt h.broad,
    (cont h.toRest.toSun).2.1.eventually_const_lt h.away,hh.eventually_const_lt h.gap,
    continuousAt_fst.fst.eventually_mem (Ioo_mem_nhds h.left h.right),
    continuousAt_fst.snd.eventually_mem (Iio_mem_nhds h.down)] with z hz hw hb ha hp hd he
  let u:=form z
  have hs:Sun u:=⟨zero_lt_one.trans hz,hp.1,hp.2,hd,ha⟩
  have ho:u.α=0:=by unfold Params.α;rw [height_eq hs.range,show Ascend.height u (base u)=0 from sub_eq_zero.mpr he,neg_zero,zero_div]
  exact ⟨Birch.rest hs hz.le ho hb,hw⟩
theorem Floor.shuttle (h:Floor P a v p y) (hg:0<grade p):
    ∀ᶠz in 𝓝 ((code p,y),(0:ℝ)),Stop P a v (form z.1.1) z.1.2→0≤z.2→
    let r:=pearl p 1 y z
    Cost a (form r.1) r.2 ∧ Grove v (form r.1) ∧ Swept (fun t=>(pearl p 1 y (z.1,t)).1) z.2:=by
  let b:=((code p,y),(0:ℝ))
  let G:=pearl p 1 y
  have he:G b=(code p,y):=shell ..
  have hv:Tendsto G (𝓝 b) (𝓝 (code p,y)):=he ▸ (pearl_reg p 1 y b).continuousAt.tendsto
  have ht:Tendsto (fun z:Zone×ℝ=>(z.1.1,z.2)) (𝓝 b) (𝓝 (code p,(0:ℝ))):=
    (continuousAt_fst.fst.prodMk continuousAt_snd).tendsto
  have hy:=h.cost.range.1
  have hL:=h.cost.low
  have hR:0<order v p y:=ordering h.tree h.act h.cost.range (h.cost.deep h.tree)
  filter_upwards [hv.fst_nhds.eventually h.tree.spring,hv.snd_nhds.eventually (Iio_mem_nhds h.cost.low),
    lower h.tree hy h.cost.low hg (h.cost.dark h.tree.broad),
    ht.eventually (track h.tree zero_lt_one hg),
    hv.fst_nhds.eventually ((cont h.tree.toRest.toSun).2.2.eventually_const_lt hg),
    hv.fst_nhds.eventually (v.L_cont.continuousAt.eventually_const_lt h.act.2.2.1),
    hv.eventually ((order_ct h.tree.toRest.toSun v y).eventually_const_lt hR)] with z hs hu hh hk hn hl hN he hr
  let u:=form (G z).1
  let w:=form z.1.1
  have ha:u.A=w.A+z.2*(-wind p 1).1:=rfl
  have hw:u.q=w.q:=rfl
  have hc:Bank u:=by
    apply hs
    have hj:=Vale.tether (-wind p 1) w z.2
    change u.j-Ascend.ceiling u u.A u.e=w.j-Ascend.ceiling w w.A w.e at hj
    exact sub_eq_zero.mp (hj.trans (sub_eq_zero.mpr he.glow.tree.ceiling.symm))
  have hC:Cost a u (G z).2:=by
    rcases hr.eq_or_lt with hx|hx
    · have hv:G z=z.1:=by rcases z with ⟨z,t⟩;change 0=t at hx;subst t;exact shell ..
      unfold u;rw [hv];exact he.cost
    have ho:=hh hx
    have hY:a.foot≤(G z).2:=he.cost.above.trans (le_add_of_nonneg_right (mul_nonneg hr (h.tree.slide_pos hy h.cost.low).le))
    exact ⟨hY,hu,ho.le.trans he.cost.rain⟩
  have he':Angle u:=he.glow.angle
  exact ⟨hC,⟨hc,⟨he.glow.proper.1,hc.quay (hC.opens hc),hl,ranked hc hC.range (hC.deep hc) hN.le⟩,he',hn⟩,hk⟩
end Chambers.Skies.Median.Haven.Larch