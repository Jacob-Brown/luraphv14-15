How Luraph's anti format works
================================

Luraph calls pcall with code that it knows will error in order to get a stack trace.

A stack trace shows at what line an error happened and looks something like this:

troll.lua:2611: attempt to index nil with nil

Note that 2611 is the line number. Luraph simply checks if this number differs from place to place. If the line number for one part of the code is different than another, Luraph will freeze execution, preventing the target script from running.




The goal to pass this:

Every time Luraph calls pcall and tries to check the line number, we replace the line number with a 1 (any value will work, as long as it's consistent).

The implementation is this:

save the original pcall
overwrite pcall with a new function that replaces the line number with a 1

our new function works like this:

call the original pcall with all arguments passed, and save the results to a table
check if the first result is false
check if the second result is a string
use gsub to replace the line number in the second result
":123:" -> ":1:" or ":123\n" -> ":1\n"
return the results of original pcall, potentially modified
profit


the code below implements this:
==========

local newcclosure = newcclosure or function(a) return a end
local old_pcall = pcall
pcall = newcclosure(function(...)
    local results = {old_pcall(...)}
    local first = results[1]
    if type(first) == "boolean" and first == false then
        local second = results[2]
        if type(second) == "string" then
            results[2] = (second:gsub(":(%d+)([:\r\n])", ":1%2"))
        end
    end
    return unpack(results)
end)

-- put Luraph below