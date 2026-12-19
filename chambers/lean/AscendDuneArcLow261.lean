import AscendDuneArcCompact261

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

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)
variable {h:Thread p m}

theorem second (h:FullBox p b) (w:LargerSide p) (he:p.e≤3*p.C):0<p.direction.e:=by
  have hv:=mul_lt_mul_of_neg_left (show 1+p.A<3 by linarith [h.radius]) w.down
  have ht:p.e/(1+p.A)<p.C:=(div_lt_iff₀ (by linarith [w.pos])).mpr (by linarith only [he,hv])
  have hu:p.C≤(1-2*p.q)*p.C:=by nlinarith only [mul_neg_of_pos_of_neg w.left w.down]
  exact sub_pos.mpr (ht.trans_le hu)
theorem advance (j:Red p m x) (w:LargerSide p) (hb:FullBox p b)
    (ht:E≤p.e) (hu:E≤3*p.C):∃v∈span p E,p.A<v.1:=by
  have hv:0<p.field.det m:=(hb.cap_zero w (fun y hy=>(j.short hb _ hy).le) j.edge.zero (j.above w.hp).le).2
  obtain ⟨h⟩:=Load.thread (sky w) j.edge.pos j.edge.zero hv
  obtain ⟨g,hg,hh,hT⟩:=burst j w hb h
  have hE:∀ᶠt in 𝓝[>] (0:ℝ),E≤(g t).2.2.1:=by
    rcases ht.eq_or_lt with ht|ht
    · filter_upwards [self_mem_nhdsWithin] with t hs
      rw [(hh t).2,ht]
      exact le_add_of_nonneg_right (mul_pos hs (second hb w (ht ▸ hu))).le
    exact ((hg.snd_nhds.snd_nhds.fst_nhds.eventually (Ioi_mem_nhds ht)).filter_mono nhdsWithin_le_nhds).mono (fun _ hu=>hu.le)
  have hβ:∀ᶠt in 𝓝[>] (0:ℝ),0<(fit p (g t).2).β:=
    (hg.snd_nhds.eventually ((beta_cont p (base p) w.pos).eventually_mem (Ioi_mem_nhds hb.beta))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,hs,he,hβ,hr⟩:=(eventually_mem_nhdsWithin.and (hE.and (hβ.and hT))).exists
  have ha:p.A<(g t).2.1:=by
    rw [(hh t).1];exact lt_add_of_pos_right _ (mul_pos hs (Y_wide_first hb))
  exact ⟨_,⟨ha.le,he,hβ.le,_,_,hr⟩,ha⟩
theorem Red.high (j:Red p m x) (w:LargerSide p) (hβ:0≤p.β):1/3<p.q:=by
  by_contra! hd
  obtain ⟨b,hb⟩:=j.box w hβ
  let E:=min p.e (3*p.C)
  have h₀:base p∈span p E:=⟨le_rfl,min_le_left ..,hβ,m,x,j⟩
  obtain ⟨v,⟨ha,he,ht,z,r,k⟩,hl⟩:=(compact_low w hb hd).exists_isMaxOn ⟨_,h₀⟩ continuous_fst.continuousOn
  have hw:=larger_fit w (w.pos.trans_le ha)
  obtain ⟨a,hA⟩:=k.box hw ht
  obtain ⟨u,hu,hK⟩:=advance k hw hA he (min_le_right ..)
  exact hK.not_ge (hl ⟨ha.trans hu.1,hu.2⟩)
theorem hitch_high (h:Hitch f p m x):1/3<p.q:=
  Red.high ⟨h.edge,h.flat.ge,h.hot⟩ (h.toSun.large h.angle) h.away.le
end Arc
end Arch

end Chambers.Ascend.Dune
