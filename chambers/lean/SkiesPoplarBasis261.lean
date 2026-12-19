import SkiesPoplarBoard261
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

theorem collapse (h:Larch.Path v p) (ht:Bank p) (hv:Proper v p) (hi:Pin p (vertex p) i)
    (hx:x=0∨Cross p (vertex p) x) (hF:(x,code p)∈closure (Board f i)):Coast.Gust.Basis 1 f:=by
  obtain ⟨s,hs,hS⟩:=prepare h.mark ht hv hi
  obtain ⟨r,hr,hR⟩:=exists_between (sq_pos_of_pos hs)
  let z:SurfacePair:=(x,code p)
  have hc:Tendsto (fun w=>(turn p.A r w).2) (𝓝 (z,0)) (𝓝 (code p)):=by
    simpa only [turn_zero,z] using (turn_reg p.A r).continuous.snd.tendsto (z,0)
  obtain ⟨J,hJ⟩:=shines h hi hr hx
  obtain ⟨u,hu,hh⟩:=Motion.duration ((hc.eventually hS).and hJ)
  obtain ⟨w,hw,hW,he⟩:=((mem_closure_iff_frequently.mp hF).and_eventually
    (hh.and (continuousAt_snd.eventually (high h.mark hr hu)))).exists
  have h₀:Scene i v p.A s w.2:=by
    have hm:Scene i v p.A s (turn p.A r (w,0)).2:=(hW 0 ⟨le_rfl,hu.le⟩).1
    rwa [turn_zero] at hm
  obtain ⟨t,ht',hg,hl⟩:=interval hu (shallow h₀ hw.1.1) he
  have H:Glide i v f (form w.2) p.A r s t J:=by
    refine ⟨ht.pos,hR,ht'.1,?_,hw.1,?_,hg,hl⟩
    · exact fun x hx=>(hW _ ⟨hx.1,hx.2.trans ht'.2.le⟩).1
    exact fun x hx=>(hW _ ⟨hx.1.le,hx.2.trans ht'.2.le⟩).2 hw.2 hx.1
  exact H.reaches
theorem basis (h:Pass v f b p m y) (hv:v.left<0):Coast.Gust.Basis 1 f:=by
  obtain ⟨p,m,y,hmin,⟨q⟩⟩:=Sycamore.locate h
  have ht:=Rowan.weak q hmin
  obtain ⟨hm,hB,hP⟩:=q.place ht hv
  subst m
  obtain ⟨k⟩:=q.path ht
  obtain ⟨x,hx,hc⟩:=q.pick
  obtain ⟨i,hi⟩:=Vale.pin k.mark
  exact collapse k hB hP hi (hx.imp_left And.left) (gathers q hi hc)
end Chambers.Skies.Median.Haven.Poplar