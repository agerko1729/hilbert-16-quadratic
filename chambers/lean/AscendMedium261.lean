import AscendReverse261
import AscendStrict261
import BinestShape261

/-! Chart reduction of all triple chambers of leading degree zero. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine
open Bautin (Lane model)
open Offset (Raw)
open FourCycles (Params)
variable {x : U} {m : Plane}

theorem raw_medium {p : Raw} (hq : 0<p.q) (hk : p.q<1) (hC : 0<p.C)
    (hN : 0<p.N) (hz : (p.make,m)∈fired) (hy : 0<m.2) (hj : JoinedIn U x.val (reflect p.make)) :
    ∃ (z : Params) (a : Plane), z.indefinite ∧ z.admissible ∧ Nonempty (Stack z a) ∧
      JoinedIn U x.val (-(model z)) := by
  obtain ⟨w⟩ := Tests.roots hN
  have ht : 0<tr p.make m := by simpa using hz.1.2
  obtain ⟨s⟩ := strong_model w hy hz.1.1 ht.ne' hz.2.2
  have hp : w.params.indefinite := ⟨div_pos w.hr w.hs,div_pos hC (sq_pos_of_ne_zero w.B_ne),hq,hk⟩
  have hs := (s.indefinite_sink hp).1
  rw [Tests.Roots.scalar] at hs
  rw [←field_trace,Tests.spec] at ht
  have hb := neg_of_mul_neg_left hs ht.le
  have hjoin := hj.trans (reversed_model w hb hz.2.1)
  have hreg := (neg_U _).mp hjoin.target_mem
  exact ⟨_,_,hp,s.strict hp (s.low_index hreg hp),⟨s⟩,hjoin⟩

theorem medium_frame (hz : (x.val,m)∈Lane) (hl : leadingTag x.val=0) :
    ∃ (z : Params) (a : Plane), z.indefinite ∧ z.admissible ∧ Nonempty (Stack z a) ∧
      JoinedIn U x.val (-(model z)) := by
  have h₃ : angularTag x.val=3 := by
    rcases angularTag_cases x.val with ht|ht
    · have hh := lane_high hz ht
      omega
    exact ht
  let f := x.val
  let g := Chart.transform f
  have ha := Chart.form x.2 h₃ (by omega)
  obtain ⟨M,u,hm,hM,hj⟩ := Chart.normalize x.2 h₃ (by omega)
  have hk : leadingTag (Chart.transform x.val)=0 := (tags_eq (mk_eq_of_joined hj.joined_subtype)).2.symm.trans hl
  obtain ⟨hq,hq',hC,_⟩ := ha.tags.resolve_right (by rintro ⟨_,_,h'⟩;omega)
  obtain ⟨he,hs,hy⟩ := rect_down ha.1 (lane_push hM hm hz)
  let p := Tests.down (Binest.raw g)
  let a := flipY (act M m+u)
  have hh : JoinedIn U x.val (reflect p.make) := by
    change JoinedIn U x.val (reflect (Tests.down (Binest.raw (Chart.transform x.val))).make)
    rwa [he,reflect_twice]
  obtain ⟨b,hb,_,hs,ht⟩ := mixed_b hs (Eventually.of_forall (fun _ => True.intro))
  let z := adjust p a b
  have htr : 0<tr z.make a := by simpa using hs.1.2
  have hN := raw_positive (p:=z) hq hq' hb (no_flat hs) hy htr.ne' hs.2.2
  exact raw_medium (p:=z) hq hq' hC hN hs hy (hh.trans (reflected_path _ ht))

end Chambers.Ascend
