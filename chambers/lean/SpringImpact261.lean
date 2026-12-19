import SpringHeld261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
theorem Land.noRed (h:Land f p M N m) (ht:0<tr p.make m) (w:Fleet f p m) (hv:w.Slide N)
    (hu:Tendsto w.x tail (𝓝 x)) (hz:Red p m x G):False:=by
  have he:(field p.make).eval m=0:=(field_eval ..).trans h.zero
  have hg:m∈(field p.make).good:=(disk_marks _).subset_good ⟨G,strong_orbit hz.orbit he
    (horizontal p) ((field_trace ..).trans_ne ht.ne') ((h.room ht).surround hz.orbit)⟩
  have ha:Open p m:=⟨h.up,ht,hg⟩
  rcases hz.up.eq_or_lt with hd|hd
  · obtain ⟨a,hv,hk⟩:=hv
    obtain ⟨i,hi⟩:=(((hv.prodMk_nhds w.marks).prodMk_nhds hu).eventually (forbids h.family ha hz.hit hd.symm)).exists
    have hj:=w.haul i
    have hh: w.x i∈hits (field (w.v i).make) (w.n i):=(w.red i).hit
    rw [hk i] at hj hh
    exact hi (h.past _ ⟨_,hj⟩) hj.1.1.zero hh
  exact h.not_live (h.family.strong ha hz.hit hd)
theorem Land.opened (h:Land f p M N m) (w:Fleet f p m) (hv:w.Slide N) (hp:0<tr p.make m):¬w.Guarded:=by
  intro he
  rcases w.fork (h.room hp) h.family he with hh|⟨x,G,hu,hz⟩
  · exact hp.ne' hh.2
  exact h.noRed hp w hv hu hz
end Chambers.Rock.Spring