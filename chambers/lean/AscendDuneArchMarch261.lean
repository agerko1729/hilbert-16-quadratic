import AscendDuneArchFlow261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}
def Before (f:Coeff) (g:ℝ→Params) (s t:ℝ):=∀x∈Ico s t,Near f (g x)
theorem Before.touch (h:Before f g s t) (hs:s<t) (ht:ContinuousAt (fun x=>codeP (g x)) t):
    Touch 1 false f (codeP (g t)):=by
  intro hn
  obtain ⟨x,hx,hr⟩:=((show ∀ᶠr in 𝓝[<] t,r∈Ioo s t from Ioo_mem_nhdsLT hs).and
    ((ht.eventually (eventually_eventually_nhds.mpr hn)).filter_mono nhdsWithin_le_nhds)).exists
  exact (h _ (Ioo_subset_Ico_self hx)).touch hr
theorem advance (h:Near f (g s)) (hs:s≤t)
    (hv:∀x∈Icc s t,ContinuousAt (fun t=>codeP (g t)) x ∧ (codeP (g x)).2.2.2=0)
    (hz:∀x∈Icc s t,Near f (g x)→Nurture 1 false (codeP (g x)))
    (hw:∀x∈Ioc s t,Before f g s x→Weak (g x)):Near f (g t):=by
  apply Duets.forever (Q:=fun t=>Near f (g t)) h _ _ t ⟨hs,le_rfl⟩
  · intro x hx hh
    have hk:Weak (param (codeP (g x))):=by simpa using hh.toWeak
    filter_upwards [(hv _ hx).1.eventually (hk.near.and (hh.touch.keep (hz _ hx hh)))] with y hy hr
    exact ⟨by simpa using hy.1 (hv _ hr).2,hy.2 (hv _ hr).2⟩
  intro x hx hb
  exact ⟨hw _ hx hb,Before.touch hb hx.1 (hv _ (Ioc_subset_Icc_self hx)).1⟩
theorem Before.hot (h:Before f g s t) (hs:s<t)
    (hz:∀x∈Ico s t,Near f (g x)→Nurture 1 false (codeP (g x))):
    ∀ᶠx in 𝓝[<] t,Near f (g x) ∧ Nurture 1 false (codeP (g x)):=by
  filter_upwards [Ioo_mem_nhdsLT hs] with x hx
  exact ⟨h _ (Ioo_subset_Ico_self hx),hz _ (Ioo_subset_Ico_self hx) (h _ (Ioo_subset_Ico_self hx))⟩
theorem Before.exit (h:Before f g s t) (hs:s<t) (ht:Channel.Lane (g t))
    (hl:∀x∈Icc s t, Local g speed d x)
    (hh:∀x∈Ico s t,∀y∈Ioo (-1:ℝ) 0,0≤power (g x) (d x) y):Dune.Stream.Exit (g t):=by
  intro y hy hn
  rcases hy.eq_or_lt with rfl|hy
  · exact (div_pos_iff_of_pos_right (add_pos zero_lt_one ht.pos)).mp ht.away
  apply (hl t ⟨hs.le,le_rfl⟩).hold hn.ne (hn.trans ht.pos)
  filter_upwards [continuousAt_fst.eventually_mem (Ioi_mem_nhds hs),
    continuousAt_snd.eventually_mem (Ioo_mem_nhds hy hn)] with z hz hw he
  have hi:z.1∈Ico s t:=⟨hz.le,he⟩
  have hk:=h _ hi
  have ha:0<(g z.1).R (-1):=(div_pos_iff_of_pos_right (add_pos zero_lt_one hk.pos)).mp hk.away
  exact ⟨Dune.rise hk.pure hw.2 hw.1 ha.le,hh _ hi _ hw,hl _ (Ico_subset_Icc_self hi)⟩
end Arch
end Chambers.Ascend.Dune
