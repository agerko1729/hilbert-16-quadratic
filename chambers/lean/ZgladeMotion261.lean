import ZgladeHill261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune.Glade
open FourCycles Confinement Restoration One.Stable
open Chambers.Affine
open Bautin (model)
open Bautin.Sky (Flight Roof)
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
variable {p c:Params} {v:Shelf.Site} {x y r t s:ℝ} {f:Coeff} {m:Plane}

namespace Spring
open Arch.Sap (Pole)
open Arch.Arc.Loom (touch_closed)
variable {T:ℝ}
def Reach (f:Coeff) (p:Params):=Touch 2 true f (codeP p) ∧ ¬circuit (model p)
structure Stream (p:Params) (s T r:ℝ):Prop extends Hill p where
  posR:0<r
  long:0<T
  short:T<1
  nonneg:0≤s
  pool:∀t∈Icc 0 T,Pool (codeP (trail p s t)) r

namespace Stream
variable (w:Stream p s T r)
include w

theorem unit (ht:t∈Icc 0 T):t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans w.short.le⟩
theorem regular (ht:t∈Icc 0 T):ContinuousAt (fun x=>codeP (trail p s x)) t:=
  (w.toHill.smooth s (w.unit ht)).comp (f:=fun x=>(s,x)) (by fun_prop)
theorem fixed (ht:t∈Icc 0 T):Pole (trail p s t):=by
  let c:=trail p s t
  have he:∀ᶠv in 𝓝 (codeP c),∃m,Pond (param v) m r:=w.pool _ ht
  obtain ⟨_,g⟩:=he.self_of_nhds
  rw [Shelf.recover] at g
  exact ⟨g.toGood,(Arch.zeros w.toSun (Arch.place w.toSun (w.unit ht))).1,g.angle⟩
theorem front (ht:t∈Icc 0 T):¬Nonempty (Flight (trail p s t)):=by
  have hA:(trail p s t).k<(trail p s t).q*(trail p s t).A:=sub_pos.mp (Arch.tail (p:=p) (a:=Arch.walk p t) w.toSun (w.toHill.higher (w.unit ht)))
  apply (w.pool _ ht).weak w.posR (w.fixed ht) _ hA
  rcases ht.1.eq_or_lt with rfl|hh
  · change 5≤(1+2*p.q)*(1+Arch.walk p 0)
    rw [Arch.walk_start];exact w.high
  exact (w.toHill.height _ ⟨hh,(w.unit ht).2⟩).le

theorem reach (ht:t∈Ioc 0 T) (hz:∀u∈Ico 0 t,Touch 2 true f (codeP (trail p s u))):
    Reach f (trail p s t):=by
  let c:=trail p s t
  have hb:=Ioc_subset_Icc_self ht
  have hg:=w.fixed hb
  have hu:∀ᶠu in 𝓝[<] t,u∈Ico (0:ℝ) t:=(show ∀ᶠu in 𝓝[<] t,u∈Ioo 0 t from Ioo_mem_nhdsLT ht.1).mono fun _ hx=>Ioo_subset_Ico_self hx
  have hv:Touch 2 true f (codeP c):=(touch_closed 2 true f).mem_of_tendsto
    ((w.regular hb).tendsto.mono_left nhdsWithin_le_nhds) (hu.mono hz)
  refine ⟨hv,fun hn=>?_⟩
  obtain ⟨z⟩:Nonempty (Flight c.flipped):=(hg.toSun.emits hg.pure hn).resolve_left (w.front hb)
  have hd:=w.toHill.gain ⟨ht.1,(w.unit hb).2⟩ w.nonneg
  have hs:0≤Ascend.score c:=by
    rw [show c=trail p s t from rfl,w.toHill.score s (w.unit hb)]
    exact mul_nonneg (Arch.tail w.toSun (w.toHill.higher (w.unit hb))).le w.nonneg
  have he:0≤Arch.squeeze c:=div_nonneg hs (mul_nonneg hg.pos.le (add_pos zero_lt_one hg.pos).le)
  obtain ⟨l,a,ha,he⟩:=Arch.push_rear (u:=z) hg.rest hg.angle hd.le (add_pos_of_nonneg_of_pos he hd)
  have hT:=(w.toHill.run s ⟨ht.1.le,ht.2.trans_lt w.short⟩).flipped hg.pos
  obtain ⟨x,hx,hh⟩:=(hu.and (l.trend hT (.inl rfl) ha he)).exists
  have hk:=w.fixed ⟨hx.1,hx.2.le.trans ht.2⟩
  exact Arch.Arc.Loom.Wall.empty hk.toGood hk.angle (Pole.sky hk (hz _ hx))
    (l.roof (hk.toSun.flip.large hk.angle) (hT.q x) (hT.C x)
      (fun y hy=>by simpa only [one_mul] using hh y hy))

theorem begin (hs:0<s) (hz:Touch 2 true f (codeP p)) (he:Touch 2 true f (step (codeP p) s)):
    Reach f (trail p s 0):=by
  refine ⟨by rwa [w.toHill.init],fun hn=>?_⟩
  have h₀:(0:ℝ)∈Icc 0 T:=⟨le_rfl,w.long.le⟩
  have hg:=w.fixed h₀
  obtain ⟨z⟩:Nonempty (Flight (trail p s 0).flipped):=(hg.toSun.emits hg.pure hn).resolve_left (w.front h₀)
  have hk:Warmer p.flipped (trail p s 0).flipped:=by
    simpa only [←w.toHill.init,Shelf.recover] using step_rear (v:=codeP p) w.pos hs
  exact Arch.Arc.Loom.Wall.empty w.toGood w.angle (Pole.sky w.toSummit.polar hz)
    ⟨hk.roof (w.toSun.flip.large w.angle) z⟩

theorem all (hs:0<s) (hz:Touch 2 true f (codeP p)) (he:Touch 2 true f (step (codeP p) s)):
    ∀u∈Icc 0 T,Reach f (trail p s u):=by
  apply Duets.forever (Q:=fun u=>Reach f (trail p s u)) (w.begin hs hz he)
  · intro t ht hh
    have hg:=w.fixed ht
    have hN:0<Ascend.score (trail p s t):=by
      rw [w.toHill.score s (w.unit ht)]
      exact mul_pos (Arch.tail w.toSun (w.toHill.higher (w.unit ht))) hs
    have hU:=(w.pool _ ht).nurture hg w.posR hN hh.2 hh.1
    have hC:=Limit.simple_no_circuit (fun _ hx=>(hg.pure _ hx).ne') hg.toSun.infinity hh.2
    have hK:Tendsto (fun x=>model (trail p s x)) (𝓝 t) (𝓝 (model (trail p s t))):=by
      simpa only [Function.comp_def,Shelf.recover] using ((Shelf.works (v:=codeP (trail p s t)) hg.left).tendsto.comp (w.regular ht))
    filter_upwards [(w.regular ht).eventually (hh.1.keep hU),hK.eventually hC] with x hx hg ht
    exact ⟨hx (w.fixed ht).rest.level,hg⟩
  exact fun _ ht hh=>w.reach ht (fun _ hs=>(hh _ hs).1)
end Stream
end Spring

end Chambers.Ascend.Dune.Glade
