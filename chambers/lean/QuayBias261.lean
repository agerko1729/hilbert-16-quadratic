import QuayReceive261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)
open Sct.Jump (B Knot)
open Sct.Jump.Wire.Flex (Panel)
variable {c:Knot v} {z:ℝ}
open Sct.Jump.Reed (lane begin analytic derivative)
open Sct.Jump (scalar)

abbrev Critical:=Sct.Jump.Unit
theorem Peak.convert (k:Peak v a) : Critical a v x ↔ Unit (decode v) (a v) x := by
  constructor
  · intro h;exact ⟨h.1,(dr_eq (k.at_hit h.1).differentiableAt).symm.trans h.2⟩
  intro h;exact ⟨h.toCross,(dr_eq (k.at_hit h.toCross).differentiableAt).trans h.flat⟩
open Ascend.Motion
open Vale (fixed fixed_reg)
theorem bias_gain (h:Area p) (ha:Pin p m a) (u:Unit p m x):
    0<col (gapD p (fixed a p)) bias (x,base p):=by
  have he : fixed a p (base p)=m := ha.point
  have hv : Cross p (fixed a p (base p)) x := he.symm ▸ u.toCross
  have hs := fixed_reg ha
  have hD := (regular_ray (fit_reg p).contDiffAt.analyticAt hs hv.ray hv.zero).1
  have hr : col (gapD p (fixed a p)) rad (x,base p)=0 := by
    rw [←Ascend.radial (D:=gapD p (fixed a p)) hD.differentiableAt]
    change deriv (δ p (fixed a p (base p))) x=0
    rw [he];exact u.flat
  have h₀ : gapD p (fixed a p) (Joint.loc p x)=0 := sub_eq_zero.mpr hv.fix
  obtain ⟨w⟩ := Joint.raw hs hv.pos hv.zero hv.ray h₀
  obtain ⟨q,hq⟩ := w.regular h.range
  exact area_bias hq h rfl h₀ hr

theorem response (k:Peak v a) (h:Critical a v x):0<deriv (fun t=>D a (x,lane v t)) 0:=by
  let p:=decode v
  have hu:0<col (gapD p (fixed a p)) bias (x,base p):=bias_gain k.sound.toArea k.pin (k.convert.mp h)
  have hm:Cross p (fixed a p (base p)) x:=h.1
  have hh : DifferentiableAt ℝ (gapD p (fixed a p)) (x,base p) :=
    (regular_ray (fit_reg p).contDiffAt.analyticAt (fixed_reg k.pin) hm.ray hm.zero).1.differentiableAt
  have hx:HasDerivAt (fun t=>(x,(lane v t).2)) bias 0:=(hasDerivAt_const _ _).prodMk ((derivative v 0).snd)
  have ht:HasDerivAt (fun t=>D a (x,lane v t)) (col (gapD p (fixed a p)) bias (x,base p)) 0:=
    hh.hasFDerivAt.comp_hasDerivAt_of_eq 0 hx (by rw [begin];rfl)
  rw [ht.deriv];exact hu
theorem below_unit (k:Peak v a) (h:Critical a v x):∀ᶠ t in 𝓝[<] (0:ℝ),D a (x,lane v t)<0:=by
  have he:D a (x,lane v 0)=0:=by rw [begin];exact sub_eq_zero.mpr h.1.fix
  filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_pos (response k h) he).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with t ht hn
  rw [sub_zero,sign_neg (show t<0 from hn)] at ht;exact sign_eq_neg_one_iff.mp ht

theorem from_left (v:Site):Tendsto (lane v) (𝓝[<] 0) (𝓝 v):=by
  simpa only [begin] using (analytic v 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
def Enter (a:Site→Plane) (v:Site):=∃ᶠ t in 𝓝[<] (0:ℝ),∃ x,Solo a (lane v t) x
theorem Solo.before {a:Site→Plane} (s:Solo a v x) (hy:0<y) (he:0<D a (y,v)):x<y:=by
  rcases lt_trichotomy x y with hh|rfl|hh
  · exact hh
  · exact (he.ne' s.zero).elim
  exact (he.not_gt (s.left hy hh)).elim

theorem controlled (k:Peak v a) (hw:(decode v).α=0) (hs:Shelf a v x):∀ᶠ w in 𝓝 v,Shelf a w x:=by
  obtain ⟨r,hr,he⟩:=Peak.tiny k hw
  have hh:Sct.Jump.window a v r x:=fun y hy=>hs _ ⟨hr.trans_le hy.1,hy.2⟩
  filter_upwards [he,k.window hh] with w hw hh t ht
  exact (le_total t r).elim (fun h=>hw _ ⟨ht.1,h⟩) (fun h=>hh _ ⟨h,ht.2⟩)

theorem no_hit (k:Peak v a) (hw:(decode v).α=0) (hp:∀ᶠ t in 𝓝[>] (0:ℝ),0<D a (t,v)) (h:Enter a v):¬Hit a v x:=by
  intro hx
  obtain ⟨z,hz,_,hs⟩:=(show LimitRay a v x from .inr hx).above k
  obtain ⟨y,hy,he⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioo 0 x from Ioo_mem_nhdsGT hx.ray.pos).and hp).exists
  have hu:=from_left v
  have ht:∃ᶠ t in 𝓝[<] (0:ℝ),∀ s∈Ioo y z,0<D a (s,lane v t):=by
    have hb:=(Peak.ca k (hs y ⟨hy.1,(hy.2.trans hz).le⟩)).eventually_const_lt he
    refine (h.and_eventually (hu.eventually (hb.and (controlled k hw hs)))).mono ?_
    rintro t ⟨⟨r,hr⟩,he,hh⟩ s h'
    exact hr.right ((Solo.before hr hy.1 he).trans h'.1) (fun u hu=>hh _ ⟨hr.hit.ray.pos.trans_le hu.1,hu.2.trans h'.2.le⟩)
  have hm:IsLocalMin (scalar a v) x:=by
    filter_upwards [Ioo_mem_nhds hy.2 hz] with s hs'
    have hc:=Peak.ca k (hs s ⟨hy.1.trans hs'.1,hs'.2.le⟩)
    rw [show scalar a v x=0 from sub_eq_zero.mpr hx.fix]
    by_contra! hn
    obtain ⟨t,h₁,h₂⟩:=(ht.and_eventually (hu.eventually (hc.eventually_lt_const hn))).exists
    exact h₂.not_gt (h₁ s hs')
  have hd:Critical a v x:=⟨hx,(dr_eq (k.at_hit hx).differentiableAt).trans hm.deriv_eq_zero⟩
  obtain ⟨t,ht,hv⟩:=(ht.and_eventually (below_unit k hd)).exists
  exact hv.not_gt (ht x ⟨hy.2,hz⟩)
def Inner (a:Site→Plane) (v:Site) (x:ℝ):=Critical a v x ∧ ∀ y,0<y → y<x → D a (y,v)≤0

theorem inner (k:Peak v a) (h:Enter a v) (hx:Critical a v x):Inner a v x:=by
  refine ⟨hx,?_⟩
  intro y hy hh
  by_contra! hn
  have hs:Sct.Jump.window a v y x:=fun z hz=>
    disk_return hx.1.periodic hx.1.surrounds hx.1.zero (horiz _) hx.1.ray.pos hx.1.launch_mem _ ⟨hy.trans_le hz.1,hz.2⟩
  have ht:∀ᶠ t in 𝓝[<] (0:ℝ),0<D a (y,lane v t) ∧ Sct.Jump.window a (lane v t) y x:=
    (from_left v).eventually (((Peak.ca k (hs y ⟨le_rfl,hh.le⟩)).eventually_const_lt hn).and (k.window hs))
  obtain ⟨t,⟨r,hr⟩,⟨hy',hz⟩,hx'⟩:=(h.and_eventually (ht.and (below_unit k hx))).exists
  obtain ⟨u,hu,he,_⟩:=One.Stable.find_cross false (f:=Confinement.delta (decode (lane v t)).field (a (lane v t))) hh
    (fun _ hi=>((hz _ hi).regular hr.frame.eval).1.sub analyticAt_id) ⟨hy'.le,hx'.le⟩
  exact ((Solo.before hr hy hy').trans_le hu.1).ne' (hr.only _ ⟨hr.frame.eval,hr.frame.height,hz _ hu,sub_eq_zero.mp he⟩)


end Chambers.Quay
