import ZephyrBrookFloor261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Brook
open Stream.Rill
variable {t:ℝ}
namespace High
variable (h:High p) (hp:Good p)
include h hp
theorem air (ht:p.A≤t):Air (run p t):=⟨h.fine hp ht,h.angle,(h.places ht).1⟩
def travels (f:Coeff) (p:Params) (t:ℝ):=Touch 1 true f (road p t)∧Nurture 1 true (road p t)
theorem open_trip (ht:p.A≤t) (hr:travels f p t):∀ᶠu in 𝓝 t,travels f p u:=by
  filter_upwards [(h.smooth ht).eventually (hr.1.keep hr.2),(h.smooth ht).eventually
    (eventually_eventually_nhds.mpr hr.2)] with u h₁ h₂
  exact ⟨h₁ rfl,h₂⟩
theorem finish (ht:p.A<t) (hh:∀u∈Ico p.A t,travels f p u):travels f p t:=by
  have hL:∀ᶠu in 𝓝[<] t,u∈Ico p.A t:=(show ∀ᶠu in 𝓝[<] t,u∈Ioo p.A t from Ioo_mem_nhdsLT ht).mono (fun _ hu=>Ioo_subset_Ico_self hu)
  have hv:=h.high ht.le
  have k:=h.air hp ht.le
  have hT:Touch 1 true f (road p t):=Lake.mark_closed.mem_of_tendsto ((h.smooth ht.le).tendsto.mono_left nhdsWithin_le_nhds)
    (hL.mono fun u hu=>(hh u hu).1)
  have htouch (u:ℝ) (hu:u∈Icc p.A t):Touch 1 true f (codeP (run p u)):=by
    rw [run,Shelf.record]
    exact hu.2.eq_or_lt.elim (fun he=>he.symm ▸ hT) (fun he=>(hh u ⟨hu.1,he⟩).1)
  have hc:¬circuit (model (run p t)):=by
    apply k.clear
    rintro ⟨u⟩
    obtain ⟨l,r,hP,hV⟩:=lift u hv
    apply Glen.avoid (h.track ht.le) l k.toSun hP (by simpa only [one_mul] using hV)
    filter_upwards [hL] with u hu
    exact ⟨h.air hp hu.1,by simpa only [run,Shelf.record] using (hh u hu).2⟩
  have he:Arch.NoUpper (run p t):=by
    intro x hx
    let q:=run p t
    have h₁:=htouch t ⟨ht.le,le_rfl⟩
    obtain ⟨a⟩:=air_scene k
    have hd:=h.moves ht.le a hx (neutral k hv.bright h₁ hx)
    have hpt:a.mark (codeP q)=vertex q:=a.point
    have hzero:a.gap (road p t,x)=0:=by
      rw [←Shelf.record (road p t)]
      change a.gap (codeP q,x)=0
      simp only [Arch.Arc.Loom.Scene.gap,Shelf.recover,hpt]
      exact sub_eq_zero.mpr hx.fix
    have hh:=eventually_nhdsWithin_sign_eq_of_deriv_pos hd hzero
    have hstem:Duets.Stem q (vertex q) x:=disk_return hx.periodic hx.surrounds hx.zero (horiz q) hx.ray.pos hx.launch_mem
    have hr:=k.toGood.rest k.level
    have htend:Tendsto (road p) (𝓝[<] t) (𝓝 (codeP q)):=by
      rw [show codeP q=road p t from Shelf.record _]
      exact (h.smooth ht.le).tendsto.mono_left nhdsWithin_le_nhds
    have ha:0<(a.mark (codeP q)).2:=by rw [a.point];exact k.pos
    have hW:=weak_stem (v:=codeP q) (by simpa using k.toGood) a.smooth
      (by simpa only [Shelf.recover,hpt] using hr.zero) (by simpa only [Shelf.recover,hpt] using hr.weak) (y:=x) (by simpa only [Shelf.recover,hpt] using hstem)
    obtain ⟨u,hu,hd,hm,hup,hR⟩:=(hL.and ((hh.filter_mono nhdsWithin_le_nhds).and (htend.eventually (a.solved.and
      ((a.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds ha)).and hW))))).exists
    have hz:a.gap (road p u,x)<0:=sign_eq_neg_one_iff.mp (hd.trans (sign_neg (sub_neg.mpr hu.2)))
    have j:=h.air hp hu.1
    have h₀:=hR hm
    have he:=j.toSun.upper_eq j.pure j.pos (j.toGood.rest j.level).zero hup hm
    change Δ (run p u) (a.mark (road p u)) x<0 at hz
    rw [he] at h₀ hz
    exact hz.not_ge (level j (h.high hu.1).bright (htouch _ (Ico_subset_Icc_self hu)) x hx.ray.pos h₀)
  have hi:Light (run p t):=⟨k,hv.bright,hc,he⟩
  exact ⟨hT,by simpa only [run,Shelf.record] using hi.here⟩
theorem carry (hw:Light p) (hc:Touch 1 true f (codeP p)) (ht:p.A≤t):Touch 1 true f (codeP (run p t)):=by
  have hi:travels f p p.A:=by rw [travels,h.first hp];exact ⟨hc,hw.here⟩
  have ht:=Duets.forever hi (fun u hu hv=>(h.open_trip hp hu.1 hv).mono fun _ he _=>he)
    (fun u hu hv=>h.finish hp hu.1 hv) t ⟨ht,le_rfl⟩
  simpa only [run,Shelf.record] using ht.1
end High

end Brook

end Zephyr
end Chambers.Ascend.Dune
