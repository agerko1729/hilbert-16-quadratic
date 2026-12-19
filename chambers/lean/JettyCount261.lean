import JettyLower261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement One.Stable
variable {p:Params} {m:Plane} {L I J x y z t:ℝ}
namespace Curl
variable (w:Curl p m L I J) (hp:SinkMode p)
include w hp
theorem on_left (h:Cross p m x) (k:Cross p m y) (hx:x<I) (hy:y<I):x=y:=by
  wlog hv:x<y generalizing x y
  · rcases (le_of_not_gt hv).eq_or_lt with he|he
    · exact he.symm
    exact (this k h hy hx he).symm
  obtain ⟨a,ha,hh⟩:=w.lower h.ray.pos
  obtain ⟨r,hr,hf,hd⟩:=hh.drop hv ha.le (hy.trans w.ij).le
    (sub_eq_zero.mpr h.fix).ge (sub_eq_zero.mpr k.fix).le
  exact ((w.rising hp hf (hr.2.trans_lt hy)).not_ge hd).elim
theorem on_right (h:Cross p m x) (k:Cross p m y) (hx:x∈Ioo I J) (hy:y∈Ioo I J):x=y:=by
  wlog hv:x<y generalizing x y
  · rcases (le_of_not_gt hv).eq_or_lt with he|he
    · exact he.symm
    exact (this k h hy hx he).symm
  obtain ⟨r,hr,hf,hd⟩:=w.lift hv (w.li.trans hx.1).le hy.2.le
    (sub_eq_zero.mpr h.fix).le (sub_eq_zero.mpr k.fix).ge
  exact ((w.fall_strict hp hf ⟨hx.1.trans_le hr.1,hr.2.trans_lt hy.2⟩).not_ge hd).elim
theorem exactly (ht:∀ r≥J,¬Cross p m r):(p.field.nest m).encard=2:=by
  obtain ⟨x,hx,h,_⟩:=w.first
  obtain ⟨y,hy,k,_⟩:=w.second
  have he:hits p.field m={x,y}:=by
    ext z
    simp only [mem_insert_iff,mem_singleton_iff]
    constructor
    · intro hu
      have hh:Cross p m z:=⟨w.zero,w.pos,hu.1,sub_eq_zero.mp hu.2⟩
      have hz:z<J:=lt_of_not_ge fun hg=>ht z hg hh
      rcases lt_trichotomy z I with hf|rfl|hf
      · exact .inl (w.on_left hp hh h hf hx.2)
      · exact (w.up.ne' hu.2).elim
      exact .inr (w.on_right hp hh k ⟨hf,hz⟩ hy)
    rintro (rfl|rfl)
    · exact ⟨h.ray,sub_eq_zero.mpr h.fix⟩
    exact ⟨k.ray,sub_eq_zero.mpr k.fix⟩
  rw [le_antisymm (nest_hits p m) (hit_count w.good (horiz p) w.sink.ne),he,encard_pair (hx.2.trans hy.1).ne]
end Curl
end Chambers.Ascend.Basin