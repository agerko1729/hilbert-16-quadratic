import SkiesPoplarSpark261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Poplar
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

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {a r u:ℝ}
open Vale (Pin depth)
open FourCycles.Confinement (Signed)
variable {i:Patch→Plane} {H:Signed (field (model p)) (vertex p)}

theorem dark (h:Larch.Path v p) (hg:grade p≤0):∃J,Core p (vertex p) J:=by
  obtain ⟨hm,hu⟩:=h.blank hg
  obtain ⟨i,hi⟩:=Vale.pin h.mark
  obtain ⟨H⟩:=(Vale.point_trace h.mark).sectionFlow
  have hh:∀ᶠx in 𝓝[>] (0:ℝ),HasRay p.field (vertex p) x:=by
    have hc:Continuous (fun x:ℝ=>(x,code p)):=by fun_prop
    filter_upwards [((hc.tendsto 0).eventually (Vale.Germ.physical h.mark hi H)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx ht
    simpa [hi.point] using (hx ht).1
  obtain ⟨r,hr,hh⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  obtain ⟨J,hJ,hj⟩:=exists_between (show 0<r from hr)
  have he(x)(hx:x∈Ioc 0 J):HasRay p.field (vertex p) x:=hh ⟨hx.1,hx.2.trans_lt hj⟩
  refine ⟨J,hJ,he,lt_of_not_ge fun e=>?_⟩
  rcases e.eq_or_lt with hz|hz
  · exact hu J ⟨h.mark.zero,h.mark.toArea.pos,he J ⟨hJ,le_rfl⟩,sub_eq_zero.mp hz.symm⟩
  have hv:Larch.Top (model p) (vertex p) J:=by unfold Larch.Top;rw [model_field];exact ⟨hJ,he,hz⟩
  exact hJ.not_ge ((h.ceiling J hv).trans_eq hm)
theorem shine (h:Larch.Path v p) (hg:0<grade p):∃J,Glow p (vertex p) J:=by
  obtain ⟨hd,x,hx⟩:=h.all_down hg
  obtain ⟨J,_,hj,hC,_⟩:=Vale.first_range hx (hd x hx) (lt_add_one x)
  obtain ⟨I,hI,hh⟩:=Vale.up_test h.mark hg (hx.ray.pos.trans hj)
  exact ⟨J,hC,I,hI,hh⟩
theorem shines (h:Larch.Path v p) (hi:Pin p (vertex p) i) (hr:0<r) (hx:x=0∨Cross p (vertex p) x):
    ∃J,∀ᶠw in 𝓝 ((x,code p),(0:ℝ)),Cross (form w.1.2) (i w.1.2) w.1.1→0<w.2→
    Glow (form (turn p.A r w).2) (i (turn p.A r w).2) J:=by
  let F:=turn p.A r
  have ht:Tendsto (fun w=>(F w).2) (𝓝 ((x,code p),(0:ℝ))) (𝓝 (code p)):=by
    simpa only [turn_zero] using (turn_reg p.A r).continuous.snd.tendsto ((x,code p),0)
  rcases lt_or_ge 0 (grade p) with hg|hg
  · obtain ⟨J,hJ⟩:=shine h hg
    exact ⟨J,(ht.eventually (hJ.near h.mark hi)).mono fun _ h _ _=>h⟩
  have hx:=hx.resolve_right ((h.blank hg).2 x)
  subst x
  obtain ⟨J,hJ⟩:=dark h hg
  have hk:∀ᶠw in 𝓝 (((0:ℝ),code p),(0:ℝ)),w.1.1<J:=continuousAt_fst.fst.eventually_lt_const hJ.1
  refine ⟨J,?_⟩
  filter_upwards [ht.eventually (hJ.stays h.mark hi),hk,spark h.mark hi hr] with w hh hk hs hc hw
  exact ⟨hh,_,⟨hc.ray.pos,hk⟩,hs hc hw⟩
end Chambers.Skies.Median.Haven.Poplar