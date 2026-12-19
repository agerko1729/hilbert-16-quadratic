import SkiesAshCover261
import SkiesGustHeated261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Ash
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
open Larch (Bank Proper Sap Grove)

open Trine Coast
variable {w:Data}
theorem later (h:Outer (-1) w):∀ᶠs in 𝓝[>] (0:ℝ),Backing 2 1 (atRate w s):=by
  have hr:=weak_turn h.h h.zero
  have ht:Hopf.SimpleMark w.f w.q:=⟨h.h.zn.2.1,h.h.marked.2.1.2,h.zero,h.h.regular_roots,h.h.chart.infty.1,h.safe,h.few.1,
    fun x hx hd he=>weak_unique h.h hr _ ⟨hx,hd,he⟩⟩
  obtain ⟨u,hu,he⟩:=first_mul h.h h.zero
  have hn:Hopf.first w.f w.q<0:=he.trans_lt (mul_neg_of_pos_of_neg hu (by simpa using h.sign))
  obtain ⟨R,hR,hp⟩:=Hopf.cubic ht.zero ht.trace ht.positive hn.ne
  obtain ⟨T,hT,hL⟩:=Hopf.nest_more ht.hyperbolic w.q
  have hh:(field w.f).cycles.encard=1:=by
    rw [show (field w.f).cycles=(field w.f).nest w.q by
      ext G;exact ⟨fun hG=>⟨hG,(field_eval ..).trans ht.zero,wraps h.h hr _ hG.1⟩,fun h=>h.1⟩]
    exact h.few.2
  have hv:Tendsto (fun s=>((atRate w s).f,w.q)) (𝓝[>] 0) (𝓝 (w.f,w.q)):=
    ((weak_limit h.h h.zero).prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  filter_upwards [hv.eventually (hp T hT),hv.eventually (ht.upper hR),hv.eventually hL,self_mem_nhdsWithin] with t hz hv hk hs
  have hx:=at_roots h.h t
  have hs:0<tr (atRate w t).f w.q:=at_pos h.h hs
  obtain ⟨G,hG,hi,hK⟩:=(hz hx.zn.2.1).2 (mul_neg_of_pos_of_neg hs hn)
  have hm:=hv.2 hx.zn.2.1 hs.ne' (by rw [hK];rintro _ rfl;exact hG.2)
  have hu:=hv.1
  rw [hK,encard_singleton,hh,one_add_one_eq_two] at hu
  have hd:1≤(FourCycles.Confinement.Hopf.localNest (field (atRate w t).f) w.q T).encard:=one_le_encard_iff_nonempty.mpr ⟨G,hG,hi⟩
  have hv:= (add_le_add (show 1≤((field w.f).nest w.q).encard from h.few.2.ge) hd).trans (hk hx.zn.2.1)
  rw [one_add_one_eq_two] at hv
  have hg:=encard_mono (show (field (atRate w t).f).nest w.q⊆(field (atRate w t).f).cycles from fun _ h=>h.1)
  exact ⟨⟨hx,hm,Prod.ext (le_antisymm hu (hv.trans hg)) (le_antisymm (hg.trans hu) hv)⟩,h.south,mul_pos zero_lt_one hs⟩
theorem on_side {n:ℕ} (h:Backing n 1 w):(w.f,w.q)∈Hopf.side 1 n:=
  ⟨⟨h.1.h.zn.2.1,by simpa using h.2.2⟩,h.1.reg,h.1.size⟩
theorem reached (h:Sap v p) (he:p.θ<0) (hg:Nurse f p):Gust.Basis 1 f:=by
  obtain ⟨w,hw⟩:=h.proper.install
  obtain ⟨k⟩:=passage hw
  have hv:Tendsto (fun s=>((atRate w s).f,w.q)) (𝓝[>] 0) (𝓝 (w.f,w.q)):=
    ((weak_limit hw.h hw.weak).prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  have hl:=((k.ct.tendsto' (w.f,w.q) (tag p) k.finish).comp hv).eventually (holds.near hg (bloom h))
  obtain ⟨t,ht,hk,hs⟩:=((later (h.outer hw)).and (hl.and (show ∀ᶠt in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin))).exists
  obtain ⟨u,hu,hj⟩:=hw.coast.balance
  rw [hw.coincide,show hw.pole.σ=1 from rfl] at hj
  have hm:0<w.m:=by linarith only [hj,mul_neg_of_neg_of_pos he hu]
  have hi:0≤(atRate w t).m:=by
    have hq:=weak_zero hw.h hw.weak
    rw [←hq] at hm
    change 0<w.A*w.N+(w.d+(0-rate w)) at hm
    change 0≤w.A*w.N+(w.d+(t-rate w))
    linarith only [hm,hs]
  have hh:=(k.sends ((atRate w t).f,w.q)).arrives (on_side ht)
  exact (Gust.source_heated ht hi).prepend ((hk hh.1).trans hh.2.symm)
end Chambers.Skies.Median.Haven.Ash